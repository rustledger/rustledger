# Packaging

Packaging files for the distribution channels that build from this
repository. For what users run to install, see
[`docs/getting-started/installation.md`](../docs/getting-started/installation.md);
for what a release publishes and how, see [`RELEASING.md`](../RELEASING.md).

| Channel | Files here | Maintained in |
|---------|------------|---------------|
| Fedora/RHEL (COPR) | `rpm/rustledger.spec` | this repo; COPR builds it from the tag |
| Arch Linux (AUR) | `arch/rustledger/`, `arch/rustledger-bin/` | this repo; `release-publish.yml` bumps and pushes them |
| Homebrew | none | [homebrew-core](https://github.com/Homebrew/homebrew-core/blob/main/Formula/r/rustledger.rb), autobumped by BrewTestBot |

## Homebrew

```bash
brew install rustledger
```

rustledger is in homebrew-core, and BrewTestBot opens the version-bump PR
itself after each release, so nothing here or in `release-publish.yml`
touches it.

The old tap `rustledger/homebrew-rustledger` is **deprecated**: its formula
stopped at 0.8.8. It now carries only a `tap_migrations.json` that moves
existing installs to homebrew-core on `brew update`. Anyone still on it:

```bash
brew update
brew upgrade rustledger
brew untap rustledger/rustledger
```

## Fedora/RHEL (COPR)

**Install:**

```bash
sudo dnf copr enable robcohen/rustledger
sudo dnf install rustledger
```

**Package location:** `rpm/rustledger.spec`

**COPR project:** https://copr.fedorainfracloud.org/coprs/robcohen/rustledger/
(Fedora 43–45 and rawhide, EPEL 10; x86_64 and aarch64)

The `update-copr` job in `release-publish.yml` triggers the build with
`copr-cli build-package robcohen/rustledger`. COPR fetches the spec from the
tag itself, so the version in the spec must be bumped before tagging (see
`RELEASING.md`).

### Setup (maintainer)

1. Create a Fedora account at https://accounts.fedoraproject.org/
1. Go to https://copr.fedorainfracloud.org/
1. Create the project `rustledger` with:
   - Chroots: the current Fedora releases, rawhide and EPEL, for `x86_64`
     and `aarch64`
   - Build options: enable "Internet access during builds" for cargo
1. Add a package using SCM integration:
   - Package name: `rustledger`
   - SCM type: `git`
   - Clone URL: `https://github.com/rustledger/rustledger.git`
   - Committish: leave empty (uses latest tag)
   - Spec file: `packaging/rpm/rustledger.spec`
   - Source type: `SCM`
1. Get an API token from https://copr.fedorainfracloud.org/api/. It expires
   every 180 days.
1. Add the `login` and `token` fields as the `COPR_LOGIN` and `COPR_TOKEN`
   repository secrets (`RELEASING.md` has the renewal steps).

## Ubuntu/Debian

Not packaged. A Launchpad PPA (`ppa:robcohen/rustledger`) exists but holds
**no packages**, so do not point users at it. There is no `debian/`
directory. Debian and Ubuntu users can use the release binaries,
`cargo binstall rustledger`, Homebrew on Linux, or Nix.

If a PPA is ever set up:

1. Create the PPA at https://launchpad.net/~/+activate-ppa named "rustledger"
1. Generate a GPG key for signing:
   ```bash
   gpg --full-generate-key  # RSA 4096, no expiry
   gpg --armor --export-secret-keys KEY_ID > launchpad.gpg
   ```
1. Upload the GPG public key to keyservers and Launchpad
1. Generate an SSH key for uploads:
   ```bash
   ssh-keygen -t ed25519 -C "rustledger-ci@launchpad" -f launchpad_ssh
   ```
1. Add the SSH public key to the Launchpad profile
1. Add GitHub secrets:
   - `LAUNCHPAD_GPG_PRIVATE_KEY`: content of launchpad.gpg
   - `LAUNCHPAD_SSH_PRIVATE_KEY`: content of launchpad_ssh

## Version Format

- RPM: `1.0.0~rc.18` (tilde for prereleases, sorts before 1.0.0)
- DEB: `1.0.0~rc.18-1` (tilde + debian revision)

## Migration to Official Repos

### Fedora Official

1. File Package Review Request in Bugzilla
1. Find sponsor to review
1. Package spec follows Fedora guidelines (already compatible)

### Debian Official

1. File ITP (Intent To Package) bug
1. Find Debian Developer sponsor
1. Package follows Debian Policy (already compatible)
1. Once in Debian → auto-syncs to Ubuntu
