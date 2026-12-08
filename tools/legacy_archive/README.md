# Offline archive of historical Git branches

`archive_history.py` preserves every selected commit and every file version above explicit prerequisite commits in one verified, non-thin Git bundle. It never fetches, clones, pushes, checks out files, edits the source repository, or executes archived code. Its output can be stored as a research-repository release asset without importing old upstream history into research `main`.

## Exact scope

The prerequisite commits are a declared boundary, not a claim that their older history was archived. Starting at each explicit tip, the tool reads raw commit objects and follows **every parent**, including merge parents, until it reaches those boundaries. The source repository's shallow markers cannot hide a missing intermediate parent. An unexpected root, an unused prerequisite, a missing commit/tree/blob, a gitlink, or an exceeded resource cap prevents a verified archive.

Every commit above the boundaries and the complete tree/blob closure of every such commit is inventoried. Objects contained in the explicit prerequisite snapshots are omitted from the bundle. Older prerequisite history is not traversed to find further duplicates, so an object needed above the boundary can conservatively be included even if it also existed in uninspected earlier upstream history.

The complete prerequisite **snapshots**—their commit objects, full trees, and all snapshot blob bytes—must be independently available for the restore test. Their parent histories may be absent. Only those explicit prerequisite commits become shallow boundaries in the isolated restored repository.

## Selection file

Use exact SHA-1 commit IDs and fully qualified branch refs. The following values are placeholders, not a real migration selection:

```json
{
  "schema": 1,
  "tips": [
    {
      "ref": "refs/heads/research/example",
      "commit": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    }
  ],
  "prerequisites": ["bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"]
}
```

The tool requires 1–256 tips and 1–256 distinct prerequisites. Refs may share a tip commit, but ref names must be distinct. A tip cannot itself be a prerequisite. The boundary set must actually cut every ancestry path from the selected tips, and every listed prerequisite must be reached.

## Inventory before fetching anything

```sh
python3 archive_history.py inventory \
  --source /path/to/legacy-inventory.git \
  --selection /path/to/selection.json \
  --alternate /path/to/existing-upstream-cache.git \
  --alternate /path/to/existing-research-checkout \
  --report /tmp/history-inventory.json
```

Each `--alternate` names an existing Git repository, not its `objects` directory. Alternates are supplied only through the tool subprocess environment; no alternate file or ref is written into a source repository.

Exit 0 means the local inventory is ready. Exit 2 means it is incomplete, invalid, or over budget. `missing_objects` identifies each missing SHA, expected object type, and whether it belongs to the archive or a prerequisite snapshot. `graph_issues` identifies missing commits, roots reached before a boundary, and unused boundaries. If commit/tree metadata is missing, `inventory_complete` is false and downstream objects are not yet enumerable. Byte counts include only known objects, so incomplete counts are lower bounds. Fetching or retrieving the reported objects is a separate operator action; this tool has no fetch mode or retry loop.

All Git commands disable network protocols, lazy fetching, replacement objects, system/global Git configuration, inherited Git environment overrides, and optional source locks. Existing source object alternates may be read. The isolated restore repository is created with an empty template and never receives alternate dependencies or remote configuration.

## Create and verify the archive

```sh
python3 archive_history.py archive \
  --source /path/to/legacy-inventory.git \
  --selection /path/to/selection.json \
  --alternate /path/to/existing-upstream-cache.git \
  --alternate /path/to/existing-research-checkout \
  --output-dir /tmp/new-history-archive
```

The output directory must not exist. The tool performs the inventory again, packs precisely the required object set without thin-pack mode, independently indexes that pack without alternate access, and checks that the indexed object IDs equal the complete expected set. It then creates a version-2 Git bundle with exactly the selected refs and prerequisite commit IDs.

The tool creates a separate temporary bare repository, packs and installs only the prerequisite snapshots, imports the bundle, restores the selected refs, and repeats the complete ancestry/object inventory. It compares every selected tip identity, tree ID, raw-path/mode/blob inventory digest, all preserved commit IDs, and all object types/sizes/IDs. `git fsck --full --strict` checks object content hashes, including intermediate versions absent from the final tips. This restore has no alternates and no network access. Temporary packs and the temporary restore repository are removed when the run ends; the source repositories remain untouched.

Successful output consists of:

- `research.bundle`: the single non-thin archive.
- `manifest.json`: exact selection, prerequisites, bundle size/SHA256, inventory evidence, limits, and tool SHA256.
- `manifest.sha256`: checksum of the manifest.
- `RESTORE_VERIFIED.json`: successful isolated-restore receipt bound to the manifest and bundle hashes.
- `RESTORE.md`: standalone restoration instructions.

A directory left by an interrupted or failed run is not a verified archive. A successful `RESTORE_VERIFIED.json` is required. The tool does not decide branch ownership, PR dependencies, citation migration, or deletion eligibility. Independently verify the durably uploaded bundle's size and SHA256 before using the preservation result in a deletion decision.

## Independently reproduce restoration

```sh
python3 archive_history.py verify \
  --manifest /path/to/archive/manifest.json \
  --base /path/to/local-prerequisite-repository \
  --work-dir /tmp/new-independent-restore
```

`--work-dir` must not exist. Optional `--alternate` arguments may help the **seeding source** supply prerequisite bytes; they never become restore dependencies. The restored repository is `/tmp/new-independent-restore/restore.git`; it retains the exact selected refs, prerequisite snapshot refs, and explicit shallow boundaries. `VERIFY_RESULT.json` records the result. Supplying only the prerequisite snapshot objects is sufficient: no branch-unique source object is needed outside the bundle.

## Limits and supported repositories

Default limits are 20,000 commits, 250,000 objects, 512 MiB of uncompressed archive objects, and 1 GiB of uncompressed prerequisite snapshot objects. Inventory/archive accept `--max-commits`, `--max-objects`, `--max-archive-bytes`, and `--max-base-bytes` for an explicitly reviewed larger selection. Metadata objects also have fixed caps of 16 MiB per object and 256 MiB total; tree depth is capped at 256. Local pack/fsck operations have finite timeouts and are not retried. Allow space for archive construction, a prerequisite seed pack, and the isolated restored object store.

The supported object format is Git SHA-1. Regular files, executable files, binary content, arbitrary raw Git paths, and symlinks are preserved byte-for-byte; symlinks are not followed. Gitlinks are refused because another repository's submodule content requires a separate preservation plan. Files are never materialized as a working tree. A strict Git integrity error stops verification rather than changing historical content.

## Tests

```sh
python3 -m unittest -v test_archive_history.py
```

Nine disposable local Git fixtures test deleted intermediate versions, binary bytes, executable/symlink modes, Unicode paths, merge ancestry, a missing blob in a promisor-marked repository, a shallow marker hiding a missing intermediate parent, an allowed absent parent below an explicit prerequisite, alternate-supplied source objects, bundle tampering, substituted manifest refs, and direct indexing of the bundle pack in an empty repository without prerequisite objects. No network access or real repository mutation is involved.
