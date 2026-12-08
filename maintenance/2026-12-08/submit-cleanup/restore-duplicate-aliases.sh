#!/usr/bin/env bash
set -euo pipefail
# Restore only aliases removed by duplicate-alias-cleanup-manifest.json.
# Existing refs cause GitHub to refuse creation; no branch is overwritten.
gh api --method POST repos/miracleyacchi-lab/open-math-agents/git/refs --raw-field ref=refs/heads/friedland-h1-verified-20261208 --raw-field sha=a47e62036b8a7edd627730226f08bf7e77b5f0d7
gh api --method POST repos/miracleyacchi-lab/open-math-agents/git/refs --raw-field ref=refs/heads/research/friedland-gale-dual-general-20261201 --raw-field sha=2c51b93c40315f0d44015065a3363a1ce9b3503f
gh api --method POST repos/miracleyacchi-lab/open-math-agents/git/refs --raw-field ref=refs/heads/research/friedland-heterogeneous-cauchy-20261201 --raw-field sha=2c51b93c40315f0d44015065a3363a1ce9b3503f
gh api --method POST repos/miracleyacchi-lab/open-math-agents/git/refs --raw-field ref=refs/heads/research/friedland-uniform-short-axis-increment-20261201 --raw-field sha=2c51b93c40315f0d44015065a3363a1ce9b3503f
gh api --method POST repos/miracleyacchi-lab/open-math-agents/git/refs --raw-field ref=refs/heads/research/erdos1052-universal-two-source-residue-20261129 --raw-field sha=fc37c6157781feb672f899be37486591b47a4c4e
gh api --method POST repos/miracleyacchi-lab/open-math-agents/git/refs --raw-field ref=refs/heads/research/friedland-uniform-even-grid-increment-20261130 --raw-field sha=eddfbcb385cb933c327bd0d465e779ccb841c275
