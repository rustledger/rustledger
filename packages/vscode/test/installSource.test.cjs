// Tests for install-source detection: the GitHub self-updater must stay quiet
// for a gallery install (the editor updates it) and keep working for a `.vsix`
// install and for anything it cannot classify.
//
// The manifests below are what VSCodium 1.116 wrote to `extensions.json` for
// real installs of rustledger.rustledger-vscode, trimmed to the fields read.

const assert = require("node:assert/strict");
const test = require("node:test");
const path = require("node:path");

const {
  installSourceFromManifest,
  manifestCandidates,
  detectInstallSource,
} = require(path.join(__dirname, "..", "out", "installSource.test.cjs"));

const ID = "rustledger.rustledger-vscode";
const EXT_DIR = "/home/u/.vscode-oss/extensions";

// Installed from Open VSX.
const GALLERY = [
  {
    identifier: { id: ID },
    version: "0.24.0",
    location: {
      $mid: 1,
      fsPath: `${EXT_DIR}/rustledger.rustledger-vscode-0.24.0-universal`,
      path: `${EXT_DIR}/rustledger.rustledger-vscode-0.24.0-universal`,
      scheme: "file",
    },
    relativeLocation: "rustledger.rustledger-vscode-0.24.0-universal",
    metadata: {
      source: "gallery",
      id: "01a2447b-fa24-75c2-a417-773207967e4e",
      publisherId: "01a2447b-fa27-729b-9e1b-9c41a39ff490",
      targetPlatform: "universal",
    },
  },
];

// Installed from the release `.vsix`, after the workbench has matched it to
// the gallery and written the gallery id onto it: the id alone must not make
// it a gallery install.
const VSIX_WITH_GALLERY_ID = [
  {
    identifier: { id: ID },
    version: "0.24.0",
    relativeLocation: "rustledger.rustledger-vscode-0.24.0",
    metadata: {
      pinned: true,
      source: "vsix",
      id: "01a2447b-fa24-75c2-a417-773207967e4e",
    },
  },
];

const galleryPath = `${EXT_DIR}/rustledger.rustledger-vscode-0.24.0-universal`;
const vsixPath = `${EXT_DIR}/rustledger.rustledger-vscode-0.24.0`;

test("test_installSourceFromManifest_gallery_install", () => {
  assert.equal(installSourceFromManifest(JSON.stringify(GALLERY), ID, galleryPath), "gallery");
});

test("test_installSourceFromManifest_vsix_install_with_gallery_id_stays_vsix", () => {
  assert.equal(
    installSourceFromManifest(JSON.stringify(VSIX_WITH_GALLERY_ID), ID, vsixPath),
    "vsix",
  );
});

test("test_installSourceFromManifest_trailing_separator_on_extension_path", () => {
  assert.equal(installSourceFromManifest(JSON.stringify(GALLERY), ID, `${galleryPath}/`), "gallery");
});

test("test_installSourceFromManifest_id_is_case_insensitive", () => {
  assert.equal(
    installSourceFromManifest(JSON.stringify(GALLERY), "Rustledger.Rustledger-VSCode", galleryPath),
    "gallery",
  );
});

test("test_installSourceFromManifest_entry_for_another_folder_does_not_answer", () => {
  // The manifest describes a different install of the same extension (another
  // version, or another profile's copy): it says nothing about this one.
  assert.equal(installSourceFromManifest(JSON.stringify(GALLERY), ID, vsixPath), "unknown");
});

test("test_installSourceFromManifest_location_only_entries", () => {
  // Older manifests have no `relativeLocation`.
  const { relativeLocation: _, ...objectLocation } = GALLERY[0];
  assert.equal(
    installSourceFromManifest(JSON.stringify([objectLocation]), ID, galleryPath),
    "gallery",
  );
  const stringLocation = { ...objectLocation, location: `file://${galleryPath}` };
  assert.equal(
    installSourceFromManifest(JSON.stringify([stringLocation]), ID, galleryPath),
    "gallery",
  );
});

test("test_installSourceFromManifest_unreadable_is_unknown", () => {
  const noSource = [{ ...GALLERY[0], metadata: { id: "x" } }];
  const oddSource = [{ ...GALLERY[0], metadata: { source: "resource" } }];
  for (const [label, text] of [
    ["not json", "{"],
    ["not an array", "{}"],
    ["empty", "[]"],
    ["no source recorded", JSON.stringify(noSource)],
    ["a source that is neither", JSON.stringify(oddSource)],
    ["junk entries", JSON.stringify([null, 3, { identifier: {} }])],
  ]) {
    assert.equal(installSourceFromManifest(text, ID, galleryPath), "unknown", label);
  }
});

test("test_manifestCandidates_profile_manifest_first", () => {
  assert.deepEqual(
    manifestCandidates(galleryPath, `/home/u/.config/VSCodium/User/profiles/abc/globalStorage/${ID}`),
    [
      "/home/u/.config/VSCodium/User/profiles/abc/extensions.json",
      `${EXT_DIR}/extensions.json`,
    ],
  );
  assert.deepEqual(manifestCandidates(galleryPath, undefined), [`${EXT_DIR}/extensions.json`]);
});

test("test_detectInstallSource_falls_through_missing_and_unrelated_manifests", () => {
  const files = {
    // A profile manifest that does not list this install.
    "/p/profiles/abc/extensions.json": "[]",
    [`${EXT_DIR}/extensions.json`]: JSON.stringify(GALLERY),
  };
  const read = (p) => {
    if (!(p in files)) throw new Error(`ENOENT ${p}`);
    return files[p];
  };
  assert.equal(
    detectInstallSource(ID, galleryPath, `/p/profiles/abc/globalStorage/${ID}`, read),
    "gallery",
  );
  assert.equal(detectInstallSource(ID, galleryPath, `/nowhere/globalStorage/${ID}`, () => {
    throw new Error("EACCES");
  }), "unknown");
});
