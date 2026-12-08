# H1 candidate batch: continuation procedure

- 最終確認: 2026-12-08 18:31 JST
- 根の還元: [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) はマージ済み。
- 今回の候補: 96 ファイル（還元25、証明候補71）。公式 static lint は全件合格。
- 公開 fork: [49a648823fd1aa9cb66de8886ac7da590f8af5f1](https://github.com/miracleyacchi-lab/open-math-agents/tree/49a648823fd1aa9cb66de8886ac7da590f8af5f1)、branch `submission/friedland-eight-candidates-20261208`。
- source-set SHA-256: `047ddc5b274bcf1ab0baa71cf62b115bdb8153fca86c3a542503d3ef60be0e8e`。
- 今回の upstream PR: 未作成（最終 readback で該当 PR を確認できていない）。
- 公式受理: 新候補0件、H1の正式受理は未完。H2の4子命題は未証明。
- b85 の選択された検査結果: `full_standalone_passed`。詳細は VERIFICATION.json の範囲付き記録。

## Use the exact current source snapshot

Use the public fork commit above and the 96 paths in BATCH_MANIFEST.json.
Verify the read-back commit, all SHA-256/Git-blob identities and the source-set
digest before changing an upstream PR. The existing root reduction is already
merged and is not a new addition. Check for the exact-head PR first; update the
existing matching PR if present, and avoid parallel individual submissions.

If no matching PR is confirmed, the authorized owner can create one upstream
`[batch]` PR using PR_TITLE.txt and PR_BODY.md, then read back its head and all
96 paths. Creation, receipt and official per-file acceptance must be recorded
separately. The manual sandbox route is documented by the join protocol;
the normal oma submit accepted-verdict requirement must not be bypassed by
inventing an accepted local verdict.

## Historical patches

against-main-71976a34.patch and against-pr-169348-8d17c3c1.patch are unchanged
historical artifacts for the former nine/eight-file snapshots. They do not
reconstruct the present 96-file H1 batch and should not be used for this update.
Their original application checks remain in the historical portion of
RESUBMIT_VERIFICATION.json.

## Remaining verification

Observe the official per-file checks after PR creation. The 96 static gates,
external exact arithmetic and scoped Lean diagnostics are not formal acceptance
of H1. The four non-seven H2 children remain open. No credentials, account
settings, lease request or external submission is changed by this metadata
preparation script.
