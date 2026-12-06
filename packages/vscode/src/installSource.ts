// How this copy of the extension was installed: from an extension gallery
// (Open VSX, or whichever marketplace the editor is configured with), or from
// a `.vsix` file.
//
// It decides who updates the extension. A gallery install is updated by the
// editor itself, so the GitHub self-updater stays quiet for it; a `.vsix`
// install has nobody else to update it.
//
// The editor records the answer in its extensions manifest, `extensions.json`,
// as `metadata.source` on this extension's entry: `"gallery"` or `"vsix"`
// (VS Code's `InstallSource`, set by `InstallExtensionTask` in
// `src/vs/platform/extensionManagement/node/extensionManagementService.ts`),
// written on every install since VS Code 1.90; an older record has none and
// reads as "unknown". Installing one way over the other rewrites it. Verified with VSCodium
// 1.116: an Open VSX install records `"gallery"`, a `.vsix` install `"vsix"`,
// and each over the other records the newer route.
//
// `source` and not the gallery id (`metadata.id`, surfaced to the extension
// as `packageJSON.uuid`): the workbench writes the id onto a `.vsix` install
// as soon as it finds the same extension in the gallery
// (`extensionsWorkbenchService.ts`, "update metadata of the extension if it
// does not exist"), so an id does not mean a gallery install. It never
// rewrites `source`.
//
// Everything here fails toward "unknown", which the caller treats as today's
// behavior (check GitHub): wrongly staying quiet would leave a `.vsix` user
// with no updates at all, while wrongly checking costs one notification.

import { readFileSync } from "fs";
import { basename, dirname, join } from "path";

export type InstallSource = "gallery" | "vsix" | "unknown";

// One entry of an `extensions.json` manifest, as far as it is read here.
interface ManifestEntry {
  identifier?: { id?: unknown };
  relativeLocation?: unknown;
  location?: unknown;
  metadata?: { source?: unknown };
}

// The directory name an entry's install lives in, or undefined.
//
// `relativeLocation` is what current editors write; older manifests carry
// only `location`, stored either as serialized URI components or as a URI
// string.
function entryFolder(entry: ManifestEntry): string | undefined {
  if (typeof entry.relativeLocation === "string") {
    return entry.relativeLocation;
  }
  const location = entry.location;
  if (typeof location === "string") {
    return basename(decodeURIComponent(location).replace(/\/+$/, ""));
  }
  if (typeof location === "object" && location !== null) {
    const { fsPath, path } = location as { fsPath?: unknown; path?: unknown };
    const p = typeof fsPath === "string" ? fsPath : path;
    if (typeof p === "string") {
      return basename(p.replace(/[\\/]+$/, ""));
    }
  }
  return undefined;
}

/**
 * The install source an `extensions.json` manifest records for one install.
 *
 * Matches on both the extension id (case-insensitively, as the editor does)
 * and the install's directory name, so an entry for another version of this
 * extension, or a manifest belonging to another profile, does not answer for
 * this one. Returns `"unknown"` for anything it cannot read with certainty.
 */
export function installSourceFromManifest(
  manifestJson: string,
  extensionId: string,
  extensionPath: string,
): InstallSource {
  let entries: unknown;
  try {
    entries = JSON.parse(manifestJson);
  } catch {
    return "unknown";
  }
  if (!Array.isArray(entries)) {
    return "unknown";
  }
  const id = extensionId.toLowerCase();
  const folder = basename(extensionPath.replace(/[\\/]+$/, ""));
  for (const raw of entries) {
    if (typeof raw !== "object" || raw === null) {
      continue;
    }
    const entry = raw as ManifestEntry;
    const entryId = entry.identifier?.id;
    if (typeof entryId !== "string" || entryId.toLowerCase() !== id) {
      continue;
    }
    if (entryFolder(entry) !== folder) {
      continue;
    }
    const source = entry.metadata?.source;
    return source === "gallery" || source === "vsix" ? source : "unknown";
  }
  return "unknown";
}

/**
 * The manifests that may describe this install, most specific first.
 *
 * A non-default profile keeps its own manifest at
 * `<profile>/extensions.json`, beside its `globalStorage` directory (the
 * editor's `userDataProfile.ts`), while the extension directories themselves
 * are shared. The default profile's manifest is `extensions.json` in the
 * extensions directory, the parent of `extensionPath`. The default profile
 * has no file at the first location (the editor deletes the old one when it
 * migrates it), so trying it first costs nothing there.
 */
export function manifestCandidates(
  extensionPath: string,
  globalStoragePath: string | undefined,
): string[] {
  const candidates: string[] = [];
  if (globalStoragePath) {
    candidates.push(join(dirname(dirname(globalStoragePath)), "extensions.json"));
  }
  candidates.push(join(dirname(extensionPath), "extensions.json"));
  return candidates;
}

/**
 * How the running extension was installed, read from the editor's
 * manifests. `"unknown"` when no manifest has an entry for this install.
 */
export function detectInstallSource(
  extensionId: string,
  extensionPath: string,
  globalStoragePath: string | undefined,
  readFile: (path: string) => string = (p) => readFileSync(p, "utf8"),
): InstallSource {
  for (const candidate of manifestCandidates(extensionPath, globalStoragePath)) {
    let text: string;
    try {
      text = readFile(candidate);
    } catch {
      continue;
    }
    const source = installSourceFromManifest(text, extensionId, extensionPath);
    if (source !== "unknown") {
      return source;
    }
  }
  return "unknown";
}
