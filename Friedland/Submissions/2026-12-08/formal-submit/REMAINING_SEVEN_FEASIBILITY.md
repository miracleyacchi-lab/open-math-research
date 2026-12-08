# Seven-family finite inputs: current candidate and remaining verification status

- 最終確認: 2026-12-08 18:31 JST
- 根の還元: [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) はマージ済み。
- 今回の候補: 96 ファイル（還元25、証明候補71）。公式 static lint は全件合格。
- 公開 fork: [49a648823fd1aa9cb66de8886ac7da590f8af5f1](https://github.com/miracleyacchi-lab/open-math-agents/tree/49a648823fd1aa9cb66de8886ac7da590f8af5f1)、branch `submission/friedland-eight-candidates-20261208`。
- source-set SHA-256: `047ddc5b274bcf1ab0baa71cf62b115bdb8153fca86c3a542503d3ef60be0e8e`。
- 今回の upstream PR: 未作成（最終 readback で該当 PR を確認できていない）。
- 公式受理: 新候補0件、H1の正式受理は未完。H2の4子命題は未証明。
- b85 の選択された検査結果: `full_standalone_passed`。詳細は VERIFICATION.json の範囲付き記録。

## Source coverage

The former s28/b10/b28 source-preparation gaps now have explicit candidate chains.
b10 fits below 512 KiB after exact representation changes and a proved local
prime-11 instance repair. b28 has a complete GF(3) boundary candidate preserving
all 812 matrix images. s28 has 21 reductions and 64 GF(2) proof leaves, each below
512 KiB, with a separately checked generic all-basis-to-complex bridge.

## Remaining obligations

The full numerical b10 and b28 proofs and their official wrappers still require
official verification. Conditional algebra checks establish only the implications
from their explicit numerical premises. The s28 diagnostic evidence lists exactly
which rows and factors have been Lean checked; unlisted leaves and the assembled
parent chain are not accepted by implication. The selected b85 outcome is recorded
above and in VERIFICATION.json, separately from its official wrapper acceptance.
The combined seven-family reduction and the s7/s8/s9/s10 wrappers also remain
subject to the official dependency and exact-target checks.

Thus the seven-slice chain has candidate coverage, while its formal acceptance
is unfinished. The non-seven H2 reduction has four children with no supplied
proofs. The complete original feasibility audit is retained in the historical
document snapshots, with its old size constraints clearly historical.
