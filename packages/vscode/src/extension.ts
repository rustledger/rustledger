import { execFileSync } from "child_process";
import { createWriteStream } from "fs";
import { get } from "https";
import { tmpdir } from "os";
import { dirname, join } from "path";
import * as vscode from "vscode";
import {
  ExecuteCommandRequest,
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
} from "vscode-languageclient/node";
import type {
  DynamicFeature,
  StaticFeature,
} from "vscode-languageclient/node";
import {
  APP_CONTROL_ISSUE_URL,
  classifyProbeError,
  probeMessage,
  type ProbeOutcome,
} from "./binaryProbe";
import { detectInstallSource } from "./installSource";

const INSTALL_URL =
  "https://rustledger.github.io/getting-started/installation.html";
const GITHUB_API_URL =
  "https://api.github.com/repos/rustledger/rustledger/releases/latest";
const VSIX_ASSET_NAME = "rustledger-vscode.vsix";

// One client per ledger root, keyed by that root's URI string.
//
// Multi-root workspaces hold independent ledgers (#1974): two folders with
// their own `main.beancount` share nothing, so they get a server each. That
// also means the SERVER needs no change — `rledger-lsp` reads
// `workspace_folders.first()` and holds one ledger, which is exactly right
// once each process is given exactly one folder.
const clients = new Map<string, LanguageClient>();

// A client that does NOT register the server's commands globally.
//
// `rledger-lsp` advertises `executeCommandProvider`, and vscode-languageclient's
// built-in ExecuteCommand feature answers by calling
// `vscode.commands.registerCommand` for each id, with no existence check and no
// `try`. Command ids come from the server, so every client's are identical by
// construction: in a multi-root workspace the second client threw
// `command 'rledger.insertDate' already exists` during `initializeFeatures` and
// never connected, leaving that folder with no diagnostics at all (#2287).
//
// Declining the feature here, rather than guarding the registration, is what
// lets the ids be registered ONCE and routed to the client that owns the
// document (see `registerServerCommands`). Guarding would let the first
// registration win and answer `showAccountBalance` from the wrong ledger.
//
// Keyed on the LSP method name rather than the feature's class: the class is an
// implementation detail of the library, the method is protocol.
class SingleCommandOwnerClient extends LanguageClient {
  public override registerFeature(
    feature: StaticFeature | DynamicFeature<unknown>,
  ): void {
    const method = (
      feature as { registrationType?: { method?: string } }
    ).registrationType?.method;
    if (method === ExecuteCommandRequest.method) {
      return;
    }
    super.registerFeature(feature as StaticFeature);
  }
}

// The server-advertised commands, registered once for the window.
//
// Deliberately NOT torn down when a client stops. `rustledger.restartServer`
// stops every client and starts new ones; re-registering on each restart would
// reintroduce the collision this exists to avoid, and the handler resolves its
// target client per invocation anyway.
const serverCommands = new Map<string, vscode.Disposable>();

// The client that owns `uri`, if any.
function clientForUri(uri: vscode.Uri): LanguageClient | undefined {
  return clients.get(rootFor(uri).root.toString());
}

// The document a command invocation is about.
//
// Mirrors the server's own precedence: `handle_execute_command_request` reads
// `arguments[0].uri` when present and otherwise falls back. Following the same
// order here means a code lens in an unfocused document still reaches the
// client that owns THAT document rather than whichever editor happens to be
// active.
function commandTargetUri(args: unknown[]): vscode.Uri | undefined {
  const first = args[0];
  if (typeof first === "object" && first !== null) {
    const candidate = (first as { uri?: unknown }).uri;
    if (typeof candidate === "string") {
      try {
        return vscode.Uri.parse(candidate);
      } catch {
        // Fall through rather than giving up. A uri that will not parse says
        // nothing about which ledger the user is in, and the active editor
        // still does; returning undefined here would drop the command on
        // whichever client happens to be first.
      }
    }
  }
  // Most invocations land here, and not only the ones with no argument at all:
  // the `showAccountBalance` lens passes a bare account string, and
  // format-on-save automation passes `{silent: true}` to `sortTransactions`.
  return vscode.window.activeTextEditor?.document.uri;
}

// Register whatever commands `client` advertises, once per id per window.
function registerServerCommands(client: LanguageClient): void {
  const advertised =
    client.initializeResult?.capabilities?.executeCommandProvider?.commands ??
    [];
  for (const command of advertised) {
    if (serverCommands.has(command)) {
      continue;
    }
    serverCommands.set(
      command,
      vscode.commands.registerCommand(command, async (...args: unknown[]) => {
        const target = commandTargetUri(args);
        // Falling back to ANY running client rather than the one that
        // advertised the command: that client may since have been stopped by a
        // restart or a removed folder, and a command that silently does nothing
        // is worse than one answered by the only server there is.
        const owner =
          (target ? clientForUri(target) : undefined) ??
          clients.values().next().value;
        if (!owner) {
          outputChannel?.appendLine(
            `No rledger-lsp client for ${command}; is a ledger open?`,
          );
          return undefined;
        }
        return owner.sendRequest(ExecuteCommandRequest.type, {
          command,
          arguments: args,
        });
      }),
    );
    outputChannel?.appendLine(`Registered server command ${command}`);
  }
}
// Created with `{ log: true }` below, so it's a LogOutputChannel — which is
// also what vscode-languageclient v10's LanguageClientOptions.outputChannel
// requires (v9 accepted a plain OutputChannel).
let outputChannel: vscode.LogOutputChannel | undefined;

function probeBinary(command: string): ProbeOutcome {
  try {
    // stderr is piped so a probe that starts and fails can say why.
    execFileSync(command, ["--version"], {
      stdio: ["ignore", "ignore", "pipe"],
    });
    return { kind: "ok" };
  } catch (err) {
    return classifyProbeError(err, process.platform);
  }
}

interface GitHubRelease {
  tag_name: string;
  assets: { name: string; browser_download_url: string }[];
}

function compareVersions(current: string, latest: string): number {
  const parse = (v: string) => v.replace(/^v/, "").split(".").map(Number);
  const [a, b] = [parse(current), parse(latest)];
  for (let i = 0; i < Math.max(a.length, b.length); i++) {
    const diff = (a[i] || 0) - (b[i] || 0);
    if (diff !== 0) return diff;
  }
  return 0;
}

async function fetchJson<T>(url: string): Promise<T> {
  return new Promise((resolve, reject) => {
    get(url, { headers: { "User-Agent": "rustledger-vscode" } }, (res) => {
      if (res.statusCode === 301 || res.statusCode === 302) {
        fetchJson<T>(res.headers.location!).then(resolve).catch(reject);
        return;
      }
      if (res.statusCode !== 200) {
        reject(new Error(`HTTP ${res.statusCode}`));
        return;
      }
      let data = "";
      res.on("data", (chunk) => (data += chunk));
      res.on("end", () => {
        try {
          resolve(JSON.parse(data));
        } catch (e) {
          reject(new Error(`Invalid JSON response: ${e}`));
        }
      });
      res.on("error", reject);
    }).on("error", reject);
  });
}

async function downloadFile(url: string, dest: string): Promise<void> {
  return new Promise((resolve, reject) => {
    get(url, { headers: { "User-Agent": "rustledger-vscode" } }, (res) => {
      if (res.statusCode === 301 || res.statusCode === 302) {
        downloadFile(res.headers.location!, dest).then(resolve).catch(reject);
        return;
      }
      if (res.statusCode !== 200) {
        reject(new Error(`HTTP ${res.statusCode}`));
        return;
      }
      const file = createWriteStream(dest);
      res.pipe(file);
      file.on("finish", () => {
        file.close();
        resolve();
      });
      file.on("error", reject);
    }).on("error", reject);
  });
}

// Whether the editor itself keeps this install up to date: true for a gallery
// install (Open VSX, or whatever marketplace the editor uses), false for a
// `.vsix` install and whenever the editor's record cannot be read. See
// `installSource.ts` for the signal and why it is not the gallery id.
function isEditorManaged(context: vscode.ExtensionContext): boolean {
  const source = detectInstallSource(
    context.extension.id,
    context.extensionPath,
    context.globalStorageUri?.fsPath,
  );
  outputChannel?.appendLine(`Extension install source: ${source}`);
  return source === "gallery";
}

// The explicit "Check for Updates" command on a gallery install.
//
// Installing the GitHub `.vsix` over it would turn it into a `.vsix` install,
// which the editor then stops updating, so this hands over to the editor's own
// update check instead.
async function explainEditorManagedUpdates(): Promise<void> {
  const check = "Check for Extension Updates";
  const result = await vscode.window.showInformationMessage(
    `rustledger was installed from ${vscode.env.appName}'s extension marketplace, so ${vscode.env.appName} keeps it up to date.`,
    check,
  );
  if (result === check) {
    try {
      await vscode.commands.executeCommand(
        "workbench.extensions.action.checkForUpdates",
      );
    } catch (error) {
      outputChannel?.appendLine(`Could not run the editor's update check: ${error}`);
    }
  }
}

async function checkForUpdates(
  context: vscode.ExtensionContext,
): Promise<void> {
  try {
    const currentVersion = context.extension.packageJSON.version;
    const release = await fetchJson<GitHubRelease>(GITHUB_API_URL);
    const latestVersion = release.tag_name.replace(/^v/, "");

    if (compareVersions(currentVersion, latestVersion) >= 0) {
      outputChannel?.appendLine(
        `Extension is up to date (v${currentVersion})`,
      );
      return;
    }

    const vsixAsset = release.assets.find((a) => a.name === VSIX_ASSET_NAME);
    if (!vsixAsset) {
      outputChannel?.appendLine(
        `Update available (v${latestVersion}) but vsix not found in release`,
      );
      return;
    }

    const update = "Update";
    const dismiss = "Dismiss";
    const result = await vscode.window.showInformationMessage(
      `rustledger extension v${latestVersion} is available (current: v${currentVersion})`,
      update,
      dismiss,
    );

    if (result === update) {
      await vscode.window.withProgress(
        {
          location: vscode.ProgressLocation.Notification,
          title: "Updating rustledger extension...",
          cancellable: false,
        },
        async () => {
          const vsixPath = join(tmpdir(), VSIX_ASSET_NAME);
          outputChannel?.appendLine(`Downloading ${vsixAsset.browser_download_url}`);
          await downloadFile(vsixAsset.browser_download_url, vsixPath);
          outputChannel?.appendLine(`Installing from ${vsixPath}`);
          await vscode.commands.executeCommand(
            "workbench.extensions.installExtension",
            vscode.Uri.file(vsixPath),
          );
          const reload = "Reload";
          const later = "Later";
          const reloadResult = await vscode.window.showInformationMessage(
            `rustledger extension updated to v${latestVersion}. Reload to activate.`,
            reload,
            later,
          );
          if (reloadResult === reload) {
            await vscode.commands.executeCommand("workbench.action.reloadWindow");
          }
        },
      );
    }
  } catch (error) {
    outputChannel?.appendLine(`Update check failed: ${error}`);
  }
}

// The ledger root a document belongs to.
//
// Its workspace folder when it has one. When it does not — a `.beancount`
// file opened with no workspace, or from outside every folder — its own
// directory stands in.
//
// A directory rather than one catch-all client with an unrestricted selector:
// selectors have no "everything except" form, so a broad fallback would also
// claim files already owned by a folder client and both servers would answer.
// Rooting on the containing directory keeps every selector disjoint by
// construction, and it preserves what single-file users have today.
function rootFor(uri: vscode.Uri): {
  root: vscode.Uri;
  folder: vscode.WorkspaceFolder | undefined;
} {
  const folder = vscode.workspace.getWorkspaceFolder(uri);
  if (folder) {
    return { root: folder.uri, folder };
  }
  return { root: vscode.Uri.file(dirname(uri.fsPath)), folder: undefined };
}

// Whether each configured binary is present, keyed BY COMMAND.
//
// Asked once per command rather than once per client, so N folders sharing a
// server path produce one missing-binary popup instead of N. Keyed rather than
// a single flag because `server.path` is readable per-resource: two folders can
// name different binaries, and caching the first answer for the second would
// report a missing binary as present, or warn about the wrong one.
const binaryChecks = new Map<string, boolean>();

async function ensureBinary(command: string): Promise<boolean> {
  const cached = binaryChecks.get(command);
  if (cached !== undefined) {
    return cached;
  }
  // Recorded BEFORE awaiting the popup: `probeBinary` is synchronous, so a
  // concurrent caller that arrives while the dialog is open reads the cached
  // answer and does not raise a second one.
  const outcome = probeBinary(command);
  binaryChecks.set(command, outcome.kind === "ok");
  if (outcome.kind === "ok") {
    return true;
  }
  const message = probeMessage(command, outcome);
  outputChannel?.warn(message);
  // Only a missing binary is fixed by installing; a blocked one is already
  // installed, so it links the issue with the workarounds instead.
  const action =
    outcome.kind === "not-found"
      ? { label: "Install", url: INSTALL_URL }
      : outcome.kind === "blocked-by-policy"
        ? { label: "Learn More", url: APP_CONTROL_ISSUE_URL }
        : undefined;
  if (action) {
    const result = await vscode.window.showWarningMessage(message, action.label);
    if (result === action.label) {
      vscode.env.openExternal(vscode.Uri.parse(action.url));
    }
  } else {
    await vscode.window.showWarningMessage(message);
  }
  return false;
}

// Start a client for one ledger root, unless one is already running for it.
// Starts in flight, so a second caller for the same root joins the first
// rather than racing it.
const starting = new Map<string, Promise<void>>();

async function startClientForRoot(
  root: vscode.Uri,
  folder: vscode.WorkspaceFolder | undefined,
): Promise<void> {
  const key = root.toString();
  if (clients.has(key)) {
    return;
  }
  // The `clients` check alone is not enough, which Copilot caught: this
  // function awaits before it records anything, so two documents from the SAME
  // folder — exactly what `startClientsForOpenDocuments` produces via
  // `Promise.all` — both passed the guard and started a server each.
  // Reproduced at 2 servers for one folder.
  //
  // Reserving the in-flight promise closes it because the reservation happens
  // in the same synchronous turn as the lookup: no other task can interleave
  // between the `get` and the `set`.
  const inFlight = starting.get(key);
  if (inFlight) {
    return inFlight;
  }
  const attempt = startClientForRootUncontended(root, folder, key);
  starting.set(key, attempt);
  try {
    await attempt;
  } finally {
    starting.delete(key);
  }
}

async function startClientForRootUncontended(
  root: vscode.Uri,
  folder: vscode.WorkspaceFolder | undefined,
  key: string,
): Promise<void> {
  // Read config against the ROOT, which is what makes a folder-level
  // `.vscode/settings.json` take effect. Without the resource argument this
  // returns the window value and every folder gets the same journal.
  const config = vscode.workspace.getConfiguration("rustledger", root);
  const command = config.get<string>("server.path", "rledger-lsp");
  const extraArgs = config.get<string[]>("server.extraArgs", []);
  const journalFile = config.get<string>("journalFile", "");
  const amountColors = config.get<boolean>("amountColors", true);
  const rootSearchMaxFiles = config.get<number>("rootSearchMaxFiles", 512);
  const rootSearchMaxBytes = config.get<number>("rootSearchMaxBytes", 67108864);

  if (!(await ensureBinary(command))) {
    return;
  }

  const serverOptions: ServerOptions = { command, args: extraArgs };

  const initializationOptions: Record<string, string | boolean | number> = {};
  if (journalFile) {
    // Left RELATIVE on purpose when the user wrote it that way. The server
    // resolves a relative journal against its workspace root
    // (`resolve_explicit_journal`), so the same `ledger/main.beancount` in two
    // folders' settings resolves to two different files — which is the whole
    // point of the request.
    initializationOptions.journalFile = journalFile;
  }

  // Only sent when turned OFF. The server defaults it on, so staying silent
  // keeps every existing client's behavior and makes this a pure opt-out.
  //
  // Turning it off stops the server advertising `documentColor`, which
  // removes the swatch that occupies a character cell beside each amount and
  // shifts colored lines out of the alignment `rledger format` produces.
  // Sign is still conveyed, by the `negative` semantic-token modifier, so
  // nothing is lost but the decoration (#2245).
  if (!amountColors) {
    initializationOptions.amountColors = false;
  }

  // How much the server's root search may read when no journalFile is set.
  // Always sent: the server validates them (out-of-range values are ignored
  // with a warning in its log) and the `rustledger` section is also synced
  // below, so a change takes effect without a restart.
  initializationOptions.rootSearchMaxFiles = rootSearchMaxFiles;
  initializationOptions.rootSearchMaxBytes = rootSearchMaxBytes;

  // Scope the selector to this root so exactly one client claims each file.
  //
  // Two spellings of the same pattern, because the two consumers take
  // different types: `createFileSystemWatcher` wants VS Code's
  // `RelativePattern` (whose `baseUri` is a `Uri`), while a
  // `DocumentFilter.pattern` is the LSP protocol's, whose `baseUri` is a
  // string. Passing the VS Code one to the selector does not type-check.
  // RECURSIVE for a workspace folder, whose ledger legitimately spans
  // subdirectories. NON-recursive for an ad-hoc directory root, and that
  // difference is load-bearing rather than cosmetic.
  //
  // An ad-hoc root can CONTAIN workspace folders: open `/w/notes.beancount`
  // while `/w/HK` and `/w/CA` are the folders, and a recursive `/w` selector
  // also matches every file those two own — two clients claiming the same
  // document, two sets of diagnostics. Verified by enumerating owners per
  // file: recursive gives 2 owners for each folder file, non-recursive gives
  // exactly 1 for every file.
  //
  // The cost is that a file outside every folder gets a client per DIRECTORY
  // rather than per tree. Only reachable for files no workspace folder owns,
  // and preferable to one document answered twice.
  const glob = folder
    ? "**/*.{beancount,bean}"
    : "*.{beancount,bean}";
  const watcherPattern = new vscode.RelativePattern(root, glob);
  const clientOptions: LanguageClientOptions = {
    documentSelector: [
      {
        scheme: "file",
        language: "beancount",
        pattern: { baseUri: root.toString(), pattern: glob },
      },
    ],
    synchronize: {
      fileEvents: vscode.workspace.createFileSystemWatcher(watcherPattern),
      // Sends `workspace/didChangeConfiguration` with the `rustledger`
      // section when it changes; the server reads the root-search caps from it.
      configurationSection: "rustledger",
    },
    initializationOptions,
    outputChannel,
    // Makes the client report THIS folder in `workspaceFolders`, so the
    // server's `folders.first()` resolves the intended root rather than
    // whichever folder happens to sort first in the window.
    workspaceFolder: folder,
  };

  // A distinct id per client: vscode-languageclient uses it for the output
  // channel and for `client.stop()` bookkeeping, and reusing one id across
  // clients makes the second silently shadow the first.
  const client = new SingleCommandOwnerClient(
    `rustledger:${key}`,
    "rustledger",
    serverOptions,
    clientOptions,
  );
  clients.set(key, client);

  try {
    await client.start();
  } catch (error) {
    // Registered before starting so a concurrent caller sees it, which means a
    // FAILED start would otherwise leave a dead client in the map — and
    // `clients.has(key)` then makes every later attempt a no-op, disabling that
    // folder until the window is reloaded. A spawn failure is usually
    // transient (binary mid-upgrade, a bad `server.path` since corrected), so
    // it must not be permanent.
    clients.delete(key);
    outputChannel?.appendLine(`Failed to start rledger-lsp for ${key}: ${error}`);
    return;
  }
  registerServerCommands(client);
  outputChannel?.appendLine(
    `Started rledger-lsp for ${key}` +
      (journalFile ? ` (journalFile: ${journalFile})` : " (auto-discovery)"),
  );
}

// Start a client for a document's root if it does not have one yet.
async function ensureClientForDocument(
  document: vscode.TextDocument,
): Promise<void> {
  if (document.languageId !== "beancount" || document.uri.scheme !== "file") {
    return;
  }
  const { root, folder } = rootFor(document.uri);
  await startClientForRoot(root, folder);
}

async function stopClient(key: string): Promise<void> {
  // Wait for an in-flight start first. Removing a workspace folder while its
  // server is still coming up would otherwise find nothing in `clients`,
  // return, and let the start finish afterwards — leaving a server running for
  // a folder that is gone.
  await starting.get(key)?.catch(() => undefined);

  const client = clients.get(key);
  if (!client) {
    return;
  }
  clients.delete(key);
  await client.stop();
  outputChannel?.appendLine(`Stopped rledger-lsp for ${key}`);
}

async function stopAllClients(): Promise<void> {
  await Promise.all([...clients.keys()].map(stopClient));
}

// Start clients for every beancount document already open.
//
// Activation happens on the first such document, but a window restored with
// several open across several folders needs one client each — waiting for a
// fresh `onDidOpenTextDocument` would leave all but one without features.
async function startClientsForOpenDocuments(): Promise<void> {
  await Promise.all(
    vscode.workspace.textDocuments.map(ensureClientForDocument),
  );
}

export async function activate(
  context: vscode.ExtensionContext,
): Promise<void> {
  // Create output channel first so it's available for logging
  outputChannel = vscode.window.createOutputChannel("rustledger", {
    log: true,
  });
  context.subscriptions.push(outputChannel);

  // Register restart command
  const restartCommand = vscode.commands.registerCommand(
    "rustledger.restartServer",
    async () => {
      outputChannel?.appendLine("Restarting rledger-lsp...");
      await stopAllClients();
      // Re-ask for the binaries: a restart is how a user retries after
      // installing one, and a cached "missing" would make that do nothing.
      binaryChecks.clear();
      await startClientsForOpenDocuments();
    },
  );
  context.subscriptions.push(restartCommand);

  // Register check for updates command
  const updateCommand = vscode.commands.registerCommand(
    "rustledger.checkForUpdates",
    async () => {
      if (isEditorManaged(context)) {
        await explainEditorManagedUpdates();
        return;
      }
      outputChannel?.appendLine("Checking for updates...");
      await checkForUpdates(context);
    },
  );
  context.subscriptions.push(updateCommand);

  // A document opened later may belong to a root with no client yet — a second
  // folder's ledger, or a file outside the workspace entirely.
  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument(ensureClientForDocument),
  );

  // Folder added or removed. Removal must stop that folder's server; addition
  // is handled when one of its documents opens.
  context.subscriptions.push(
    vscode.workspace.onDidChangeWorkspaceFolders(async (event) => {
      await Promise.all(
        event.removed.map((folder) => stopClient(folder.uri.toString())),
      );
      await startClientsForOpenDocuments();
    }),
  );

  // Settings changed. `journalFile` reaches the server only through
  // `initializationOptions`, which is sent once at startup, so the client for
  // an affected root has to be restarted rather than notified.
  //
  // Before this, changing `journalFile` did nothing until the user found the
  // restart command — true single-root as well, just less visible.
  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration(async (event) => {
      const affected = [...clients.keys()].filter((key) =>
        event.affectsConfiguration("rustledger", vscode.Uri.parse(key)),
      );
      if (affected.length === 0) {
        return;
      }
      outputChannel?.appendLine(
        `Configuration changed; restarting ${affected.length} server(s)`,
      );
      await Promise.all(affected.map(stopClient));
      // `server.path` may be what changed.
      binaryChecks.clear();
      await startClientsForOpenDocuments();
    }),
  );

  context.subscriptions.push({
    dispose: () => {
      for (const disposable of serverCommands.values()) {
        disposable.dispose();
      }
      serverCommands.clear();
    },
  });

  context.subscriptions.push({ dispose: () => void stopAllClients() });

  await startClientsForOpenDocuments();

  // Check GitHub for a newer `.vsix` in the background (don't await) if
  // enabled, and only for an install the editor does not update itself.
  const config = vscode.workspace.getConfiguration("rustledger");
  if (config.get<boolean>("checkForUpdates", true)) {
    if (isEditorManaged(context)) {
      outputChannel?.appendLine(
        `Installed from ${vscode.env.appName}'s extension marketplace; ${vscode.env.appName} manages updates`,
      );
    } else {
      checkForUpdates(context);
    }
  }
}

export async function deactivate(): Promise<void> {
  await stopAllClients();
}

// Internals exposed for `test/extension.test.cjs`.
//
// The bug this covers (#2287) only reproduces with two workspace folders in a
// real extension host, which no headless run has. What IS testable is the
// decision-making: which feature is declined, which client a command is routed
// to, and that an id is registered once rather than once per client. The test
// bundle stubs `vscode` and `vscode-languageclient/node`, so these exercise
// this file's logic and not the library's.
export const __test = {
  SingleCommandOwnerClient,
  registerServerCommands,
  commandTargetUri,
  clients,
  serverCommands,
};
