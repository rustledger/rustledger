# winget

The manifests for the **first** submission of rustledger to the Windows
Package Manager community repository,
[microsoft/winget-pkgs](https://github.com/microsoft/winget-pkgs). Once that PR
is merged, the `update-winget` job in `.github/workflows/release-publish.yml`
opens the PR for every later release with `wingetcreate update`, which keeps
everything below except the version, URLs, hashes and date. These files are
then only a record of what was first submitted. Nothing reads them, and they
are not bumped.

| Field | Value |
|-------|-------|
| `PackageIdentifier` | `rustledger.rustledger` |
| Installers | `rustledger-vX.Y.Z-x86_64-pc-windows-msvc.zip` (x64), `rustledger-vX.Y.Z-aarch64-pc-windows-msvc.zip` (arm64), from the GitHub release |
| `InstallerType` | `zip`, nested `portable`: `rledger.exe`, `rledger-lsp.exe`, `ag-rledger.exe` (each is a command on `PATH` under its file name) |
| Dependencies | `Microsoft.VCRedist.2015+.x64` / `.arm64`: the release binaries import `VCRUNTIME140.dll` (no `+crt-static`) |
| `License` | `GPL-3.0-only` |
| `ManifestVersion` | 1.28.0 |

`manifests/r/rustledger/rustledger/0.24.0/` mirrors the path the files take in
winget-pkgs.

## Validation

`winget validate` only runs on Windows. On Linux the manifests were checked
against the 1.28.0 JSON schemas from
[microsoft/winget-cli](https://github.com/microsoft/winget-cli/tree/master/schemas/JSON/manifests/v1.28.0),
and parsed by `komac submit --dry-run`:

```bash
dir=packaging/winget/manifests/r/rustledger/rustledger/0.24.0
schemas=https://raw.githubusercontent.com/microsoft/winget-cli/master/schemas/JSON/manifests/v1.28.0
nix shell nixpkgs#check-jsonschema -c sh -c "
  check-jsonschema --schemafile $schemas/manifest.version.1.28.0.json $dir/rustledger.rustledger.yaml &&
  check-jsonschema --schemafile $schemas/manifest.installer.1.28.0.json $dir/rustledger.rustledger.installer.yaml &&
  check-jsonschema --schemafile $schemas/manifest.defaultLocale.1.28.0.json $dir/rustledger.rustledger.locale.en-US.yaml"
```

The SHA256 values match both the release's `.sha256` sidecars and a fresh
download of each zip.

## Submitting the first version (maintainer)

On Windows, test the install locally first:

```powershell
winget settings --enable LocalManifestFiles   # admin shell, once
winget validate --manifest packaging\winget\manifests\r\rustledger\rustledger\0.24.0
winget install --manifest packaging\winget\manifests\r\rustledger\rustledger\0.24.0
rledger --version
```

Then submit one of three ways:

- **wingetcreate** (Windows): `wingetcreate submit --token <PAT> packaging\winget\manifests\r\rustledger\rustledger\0.24.0`
- **komac** (any OS): `GITHUB_TOKEN=<PAT> komac submit packaging/winget/manifests/r/rustledger/rustledger/0.24.0`
- **By hand**: fork microsoft/winget-pkgs, copy the directory to the same
  path there, commit, and open a PR that follows its template.

The token is a classic PAT with the `public_repo` scope. The PR runs
Microsoft's validation pipeline (download, hash, malware scan, install in a
VM) and is merged by a moderator. If a newer rustledger release is out by
then, submit that version instead: bump `PackageVersion`, the URLs, the
`InstallerSha256` values (from the release's `.sha256` files, upper-cased),
`ReleaseDate`, `LicenseUrl` and `ReleaseNotesUrl`.

After it merges, add the `WINGET_TOKEN` secret (see `RELEASING.md`, winget)
so later releases update automatically.
