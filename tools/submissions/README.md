# Small, resumable Left to Solve submissions

`submit_packet.py` transports an already reviewed proof packet. Its default mode is **offline**: it checks every source byte against the manifest and prints the source-set digest. It does not run Lean or claim official acceptance.

The successful [Friedland PR #227367](https://github.com/lefttosolve2/open-math-agents/pull/227367) established the practical route used here: fetch one upstream branch with `--depth=1 --filter=blob:none`, retain unrelated source objects by hash, initialize one fork branch at that base, push the small Git pack, then create the PR through the authenticated GitHub CLI. No old fork checkout, all-branch fetch, or giant JSON upload is needed.

## Input

Python 3.10+, Git with partial-clone support, and authenticated `gh` are needed for preparation/submission. Offline validation requires only Python. The packet directory must contain:

```text
SUBMISSION_MANIFEST.json
SHA256SUMS
files/proofs/<target>.lean
files/reductions/<target>.lean
DEPENDENCIES.json             (when existing reduction fingerprints are available)
```

The existing Friedland 98-file packet uses this format. The manifest must provide `files` entries with `file`, `bytes`, `sha256`, and `git_blob`; it must also provide `submission_files`, `total_source_bytes`, and `packet_source_set_sha256`. The latter hashes the newline-terminated, path-sorted SHA256SUMS listing. Existing reduction fingerprints are read from `DEPENDENCIES.json` → `base_reduction_dependencies` (`file`, `git_blob`). Manifest provenance fields are preserved but are not interpreted as proof verification.

Only direct `proofs/`, `reductions/`, and `statements/` `.lean` paths using ASCII letters, numbers, dots, underscores and hyphens are supported. Paths, symlinks, duplicate entries, unlisted files, UTF-8, counts and all hashes are checked. The recorded current submission limits are 200 files and 512 KiB/file; confirm the [current official protocol](https://lefttosolve.com/join) when these rules change.

## Use

First validate the local packet; this creates no files and contacts no service:

```bash
python3 submit_packet.py --packet /path/to/reviewed-packet
```

Prepare a local submission commit, with read-only access to GitHub:

```bash
python3 submit_packet.py \
  --packet /path/to/reviewed-packet \
  --fork miracleyacchi-lab/open-math-agents \
  --branch submission/my-reviewed-result \
  --work-dir /path/to/persistent-submit-work \
  --prepare
```

This initializes an isolated bare repository and fetches only upstream `main`, without source blobs or checkout. It compares every supplied prerequisite fingerprint, refuses any candidate path already present upstream, and constructs a commit containing exactly the listed additions. It records the base, commit, tree and digest in `state.json`. No remote branch or PR is created. Omit `--object-cache` to keep this small workspace self-contained; the optional cache must be an existing local Git `objects` directory whose lifetime you control.

After reviewing the printed digest and PR text, explicitly submit:

```bash
python3 submit_packet.py \
  --packet /path/to/reviewed-packet \
  --fork miracleyacchi-lab/open-math-agents \
  --branch submission/my-reviewed-result \
  --work-dir /path/to/persistent-submit-work \
  --expected-digest COPY_THE_REVIEWED_64_CHARACTER_DIGEST \
  --title '[batch] Explain this proof packet' \
  --body-file /path/to/reviewed-pr-body.md \
  --submit
```

Use the **same branch and work directory** when resuming. Before publishing, the helper looks for a PR on that exact fork branch and checks its complete changed-file list against the packet. When a prepared commit is already recorded, the PR head must equal that exact SHA; after reading the files, the live fork ref must still equal the observed PR head. An exact match is returned without another push or POST. A closed or draft PR is reported for review, not treated as a new formal submission or an accepted proof. It does not search for equivalent submissions on other branches. In particular, **do not submit the Friedland packet under a new branch: its formal PR #227367 already exists on `friedland-h1-main-20261208`.**

For a new branch, the helper creates a ref at the audited upstream base, then uses a normal fast-forward Git push. It never force-pushes or deletes a ref, and it refuses unexpected branch changes. After PR creation it reads back the actual head and every submitted Git blob ID. `receipt.json` records submission identity, not acceptance.

## Failures and verification limits

A 429 or secondary rate limit stops the entire attempt immediately. `Retry-After` and `X-RateLimit-Reset` are reported when supplied; there is no automatic retry, sleeping loop, cleanup request or follow-up API call after that error. A 5xx response or timeout also stops. A failed write response may still have taken effect, so resume the same work directory: the helper checks the branch/PR before attempting another write.

This is an additive-only submission tool. Updating an existing source or repairing an existing PR requires a separately reviewed workflow. It does not acquire a lease, search other authors' competing PRs, install Lean, bypass the official checker, infer mathematical correctness, or promise that smaller transfers eliminate GitHub rate limits. Review target eligibility and run the official checker where available before submission. Batch PRs are processed by the [official batch workflow](https://github.com/lefttosolve2/open-math-agents/blob/d42315f347401964c66bca67722f8cf2bbf85091/.github/workflows/batch-pr.yml); each file's official verdict determines acceptance.

Keep `state.json`, `receipt.json` and the isolated Git directory together outside the research repository. No tokens are read or printed by the helper. Git/gh verbose credential traces are disabled for its child commands. Commits use the fork owner's GitHub noreply address.

Preparation and submission hold an exclusive `.lock` in their work directory. A second invocation stops before reading or changing its state or contacting GitHub. Normal completion and handled failures release the owned lock. After a crash, inspect the lock's PID and the corresponding process before manually removing a stale lock; the helper never removes an existing lock automatically. Offline validation creates no lock.

## Local checks performed

```bash
python3 -m unittest -v test_submit_packet.py
```

Eighteen tests passed using temporary local Git repositories and mocked HTTP responses. They cover immutable source identity, traversal/symlink rejection, preserving unrelated/missing upstream blobs, refusing an existing candidate or changed prerequisite, preserving work-directory identity, exclusive locking and release after an error, exact PR reuse, draft/closed status, and stopping without retries on 429/403/502. The real 98-file Friedland packet also passed the offline manifest check with source-set digest `598aaa21ad5415444eb8f51bfab90600c1adebdef9fec4ec0885f64d07660fb9`. No live submission was attempted as part of those tests.
