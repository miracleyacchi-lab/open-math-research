# 承認後にそのまま送れる実装・研究タスク（未送信）

この文書は指示文のひな形。**今は編集・ビルド・担当変更・提出を開始しない。** 全員が同じ source pin を使用：研究本体 d367950139538e540e52769a5f49dd9bf3ef0db7、item4 32066b278cf308f941c30ba94b67afad085b5cc6、Eleven 44444ad2b37ab88b1f32330e544027de08c1e8cb。型の原典は [第3版TYPES](https://github.com/miracleyacchi-lab/open-math-research/blob/7b2f0ad3c384e0f4f6df2bd4f157a6d9a58fa905/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/Phase3/TYPES-v3.ja.md) と実ソース。以下に完全な入力がない C の領域は「実装せよ」ではなく「研究せよ」。

## Task 1 — 共通入口と検証済み域〔A、即着手可〕
「公式 scope は変えず、`PaperOrder126`、`PlateauEndpoint`、`BoundaryPlateau` と Phase2/3の証拠索引の重複しない実終端を使ってください。出口は `Backwards107.PaperRows Backwards107.child` の各欄に *既知の場合だけ* `GridSpan a b c (expected a b c)` を返す統一 dispatcher。新しい補助の型は `∀ {a b c : ℕ}, Strict a b c → V₄ a b c → GridSpan a b c (expected a b c)`。V₄ はピン済みの実 GridSpan 終端の具体的な数値前提の論理和として、登録した分だけ増やしてください。未受理 predicate や未証明の幾何の callback は V₄ に入れないでください。既存 terminal を exact で適用、field ごとに共通の `KnownOrResidual` 判断から枝へ渡し、元スコープの Cap と same-r 射影を `grid_on_smaller_critical_plateau` で保持してください。`Fintype` や `Nat` の比較を除き、新しい幾何証明を行わないこと。完了条件：出入口の型一致、source/import manifest、既知証人の K を回帰し、`PaperRows` への最終接続の差分が薄いこと。」

## Task 2 — CENTERED paired の有限証明書〔B、即着手可〕
「`CenteredCyclicNumeric`, `CenteredSeparated`, `CenteredMaskWeight`, `CenteredHistogram` を使用。外部出口は、既存 `PaperRows.centered` の入力に加えて *非二次かつ負の paired selector* の真という仮定を受け、`GridSpan a b c (expected a b c)` を返すこと。paired の定義は `L=a+b−2, t=c−L, r=expected, E=deficit` とし、整数 `t*(t+a+3)>2*(a−7)*L` および `∃ u : ℕ, 1≤u ∧ u*(L+1−u)≤E ∧ E<(u+1)*(L−u) ∧ u*L<E`。実 Plan を明示して以下の既存の exact 出口に入れてください。数値結果を証明の代わりにしないでください。」
```lean
-- Checked source の既存 declaration。名前空間は
-- RectangularH3.Centered.FloorRoster.Plan
-- grid_of_numerical_masks の D, ha, hn, hc, hp, hs, cap, demand
-- を同じ配置・同じ D.cyclicBanks / cyclicPairs のもので埋める。
```
「有限範囲は `a=25+u,u<23; b=a+v,v<3a; c=L+5+w,w<L−10` を列挙。`List.mem_range` と `omega` で両方向を証明。候補 (q,mask) は外部計算で生成してよいが、リスト長・色・tail/core bounds・rawWeight/demand・cap は自前の Lean boolean 検査を反映させる。生成器の bitset や midpoint の最適性は証明しない。raw の二重和をそのまま使うと重い場合だけ prefix decoder を証明。上記の overlap の単調区間を二分する checker の soundness を自然数長に関する強い帰納法で証明し、false の結果を証明に変えない。checker の cap から `opposite_iff` と `grid_of_numerical_masks`。先に3形式で strict/K と負のテスト（意図的に容量を超す）を通し、その後 a または小さな区間で分割して全域を検査。既存886点の判定が作業を複雑にする場合は28,335全体を通す。数学的証人は有限受理再生にある。新しい局所階数を作らない。」

## Task 3 — BRAID の実列と正規化〔B/Cの切り分け〕
「出口は `PaperRows.braid`。`OuterNearReceiverMinor54.lift_normalized_minor` の fixed type を使い、`ProjectedLift` と `SplitGeneralReceiverOpen186`（readback が一致するとき）へ。第4版§3の slot slice と exact arm difference を一度だけ証明するのは B。三型に対する CUBEROOT の実入力、Ccoef/Lop/Ncoef の具体構成と hrows/hzero の完全性は C の研究として別に扱ってください。テストの順序は1 receiver→非駐車 full→駐車 full→embedded→全 g。固定 slice の零を ambient open に移さない。終端は元の J の `Function.Surjective`、`grid_of_complex`。三つの rank を別の標点から足さない。HALL/MIX の出口の穴は BRAID の3タグ完了で閉じたと報告しない。」

## Task 4 — 既存の実記録・費用の接続〔A/B、即着手とC〕
「PROJECTIVE の (A/B) 108→142 と CORE_FANS の (B) hVert 値域制限を先に形式化してください。前者の出力は `actual_projective_descended_contact_dense142` の exact 型、入力は108の `ProjectiveDescended` と同じ capacity の証拠。新しい hDense を加えない。後者は558/613/629の seed,Q,base を共有し、`LinearEquiv.ofInjective` で j の像から逆を取り、595へ。`CoreFanPointwisePhysicalUpper566` と `HigherSameRealizedCharge143` を再実装しない。両方とも小さい lemma 単位で strict/K。次に C として PROJECTIVEの全箱の capacity/fixed fibre、CORE_FANSの正準以外の高さ・低接触の charge、UPPER47の HIGHER/MARKED の実 jet を研究してください。UPPER47 の INTEGER_CONTACT/CONCENTRATION はこの担当に同じ hDense を要求しない。C の完了前に全域を A/B としない。」

## Task 5 — ElevenCore と無限側の残り〔C研究、A/B 個別切出し〕
「Elevenは `ELEVEN-HANDOFF.ja.md` を最初に読んでください。固定支持の onto を禁止。`CoreFanMotionGaleMax351.literal_max_implies_gale_max351`, `CoreFanMotionRowRange294.support_rows_in_gale_range294`, `ProjectiveFixedPairGale130.actual_fixed_pair_gale_arc`, 133,297,549 を使い、実 B/Γ を同じ記録へ戻すところだけを研究。出口は `∀ {b c : ℕ}, Strict 11 b c → L 11 b+5≤c → 3*b<deficit 11 b c → 70≤b → 2*L 11 b≤c+5 → SpanAt 11 b c`。source pin のない別チャットの草稿は仮説と反例の情報としてのみ扱う。並列の無限班は smallDeficit の `SmallDeficit87.LongSecond/LongThird`、early/firstAxes/outer/largeFirst/smallWide の既存 `PaperRows` の欄を分担。FINAL-DESIGN §5の A を最初に落とし、実接線証人のない枝を整数表だけで閉じない。A の数値域の確認と C の実構成を他班の担当と重複させない。」

## Task 6 — 独立検証・公式包装〔A/Bが揃うまで小端点で検証設計〕
「研究の clean 再生は pinned toolchain/cache で、既存の guard 下で `lean -j1 -M3350 -DwarningAsError=true`、別過程で `leanchecker -v MODULE`。各 source/import SHA、公理、elapsed、peak RSS を記録。下限のテスト等を検証スクリプトに加える。公式は parent reduction が第一 import、追加 Mathlib のみ。`tools/oma.sh check <ID>`（実際の target は点の child ID を使用）の local で official lint/親compile/証明を分離、実際の file の UTF-8 byte 数を測る。提出は承認後のみ。512KiB/1200s/1800s に入ったことは実測で記録し、合格前は受理扱いしない。9,049バイトは small modulus の素の11前後の宣言の抽出値で、import・ラッパー・証明書・公式アダプターを含まない。小法の直行分だけなら ComplexSpan/GridBase の補間を推移依存から外せる。一般の法・他枝が補間を使う場合は一度だけ計上。」

## 依存順と停止条件
```text
固定 pin と Scope → Task 1 (Verified V, Cap)
                    ↘ Task 2 (CENTERED の算術証明書)
                     ↘ Task 3 (BRAID の実列)
                     ↘ Task 4 (既存 actual map と比較器)
                     ↘ Task 5 (無限 C の数学)
Task 2/3/4/5 の GridSpan → Task 1 の各 dispatcher → child → R1/H1 → H3
Task 6 は一枝単位で並行、全域の公式 package/提出は最後
```
設計はこの切分けで終了。新しい構造を採用するのは、既存の外部型を保ち、Cを実際に解決するか、A/B の推移的依存・計算が小さいことを示せる場合だけ。数学的未解決が残っても、A/B の実装準備は撤回しない。
