# H1 提出・検証状況の読取比較

日付: 2026-12-08 JST。比較 HEAD は `3538217455574830ca602cf0045ac932307da141` → `f5f51f7b0f5e9c672af52e7f910f8bdf88091737`。保存済み JSON と ledger の比較であり、upstream への新たな照会・書込み、71 proof candidates の再実行はしていない。詳細な抽出値は `H1_STATUS_SNAPSHOT.json`、元 files の identity は `SOURCE_IDENTITIES.json`。

## 主要差分

| 項目 | 基準の保存状態 | 最新 commit の保存状態 |
|---|---|---|
| 最終記録時刻 | 2026-12-08 16:21:49 JST | 2026-12-08 18:31:04 JST |
| 候補数 | 8: reductions 3、proof candidates 5 | 96: reductions 25、proof candidates 71 |
| root reduction | PR #169348 merged | 同じ root reduction が merged |
| 新候補の公式受理 | 未完 | 0、H1 の公式受理は未完 |
| upstream PR | 新 PR 作成が blocked | 最終保存 readback で matching PR 未確認、PR=null |
| b85 full standalone | 1800.34 秒 timeout、complete proof / final axiom audit 未取得 | full standalone compile、literal H4 適用・axioms、module replay が成功 |
| 全体範囲 | 8-file 提出準備 | H1 candidate dependency coverage。nonseven H2 の四子命題は open |

最新 public fork の固定 commit は `49a648823fd1aa9cb66de8886ac7da590f8af5f1`、branch は `submission/friedland-eight-candidates-20261208`。source-set SHA-256 は `047ddc5b274bcf1ab0baa71cf62b115bdb8153fca86c3a542503d3ef60be0e8e`。branch 名の eight は過去の名称で、最新版の候補数は manifest の 96 を使う。

## b85 の正確な改善と限界

保存結果の theorem は `OMA.Border85Blocks.exact_border_seven_eighty_five`、standalone type は `OMA.BorderLinearBridge.Border 7 85 2 289 7`。

- 全 standalone compile: exit 0、668.216 秒、errors=[]。style warning 一件。
- literal H4 と axiom audit: exit 0、4.426 秒。二つの対象 theorem の axiom closure は `propext`, `Classical.choice`, `Quot.sound`。
- Lean 4.33.1 の named-module replay: exit 0、613.679 秒。
- standalone body SHA-256: `96d500343f33967eff6f324f28ec2f235405514d3e9be3c2cccf3dff85336e42`。
- canonical wrapper SHA-256: `d46e963c9f2a90c774671aa8bd505786e0bc8f9f8d8ba07a7eea9d428968d4f0`。

canonical wrapper は static lint 済みだが、全 official ancestor imports に対する compilation は `not_run_against_official_ancestor_import`。module replay は pinned imported environment 内で同じ Lean kernel を用い、安全な nonpartial new declarations を再確認する範囲である。全 imported Mathlib / Lean を空環境から再構築したこと、別実装の verifier、公式 checker の acceptance を意味しない。

## 表現上の監査結論

「96 件の候補は保存済み official static gate を通過」「b85 の全 standalone component と literal H4 適用は局所確認済み」は記録に支持される。「71 proofs 全件の kernel 検証が完了」「H1 が公式受理済み」「Friedland 予想全体を形式証明した」は支持されない。保存記録自身もこれらを区別している。

過去の八件の履歴と九つの archived Lean sources は履歴として保持され、新しい 96 sources は public fork の固定 commit で参照されている。今回の graph / packet arithmetic Lean は別の研究検証対象であり、H1 の部分的局所確認を geometry の formal certification に流用しない。
