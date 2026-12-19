# 第4版：接続の再試験と残余の縮小

研究pinと小規模な試験のみ。担当変更・公式提出・本番証明への合流はしていない。以下の合格は個別の入力・戻り値の範囲だけ。

| 接続 | 今回確認した出力 | まだ必要な入力 |
|---|---|---|
| CENTERED | `paddedCount_of_overlapReceiptCheck`。逆順列の両側逆写像、隣接順、重複区間を数値受理して `paddedCount`。`Tuple.sort` 直接では3×3でも核計算が止まる試験が出たが、数値順列を検査する構成は厳格/K通過。実形式 (25,77,159) receiver 0 で実マスクから47+47荷重をLean内計算、64slot・30重複。 | `rawPick/rawColor/rawWeight` は試験名の下に原式を写した。公開 `CenteredMaskWeight` の `rawColor_eq/weight_eq` と同式であることを証明し、`Plan.paint`→数値配列→既存 `grid_of_numerical_masks` の cap へ。DのtailFits等、demand、全形式の有限被覆は別。 |
| Eleven | 実11腕で `checked_eleven_actual_lift_arc`（351→294→605）。同一seedで実Gale kernelと支持方向を持ち上げ、`x(0)=upperRawPoint447`、ペアを凍結した実余法線と W(t)=d(t)T(t)Z(t)ᵀ、一次係数を返す。厳格/K。 | 同じ literal conormal、Jacobian max、rank pivot、非零 raw 分母・rank cap が入力。297/549 の rank/covector を同じ B,Γ に合わせ、実記録支配性と費用へ。固定支持全射は要求しない。 |
| CORE_FANS | `VerticalExactProbe`：N=Z.comap W.subtype、j=N.mapQ Z W.subtype le_rfl の単射、残差から range j への所属、入れ子の線形因子と**運動全体**の rank 保存を厳格/K。既存 `codRestrict₂` と `LinearMap.llcomp`。 | 558のhRead、629の同一seed断面（i=none）から hSections を実際に抜く辺。595の行列座標から596へ。これらの実合成はメモリ上限で未完。値域包含を追加仮定に置き換えないが、断面の実供給はこの試験の外。 |
| UPPER47 HIGHER | 実際の Nat 費用式から小/大のスカラー矛盾まで、`CoreFanLiteralCharge201`、`CoreFanExpectedCharge502`、199のみで strict stdin 成功。大側の弱い ≥ を、y≥u側のstrict比較と組み合わせ、142の追加importを不要にした。 | 同じ物理点の fee と rank の下限、全域の算術justification。MARKED、INTEGER_CONTACTの実Hessian、CONCENTRATIONは別。別Kなし。 |
| PROJECTIVE | `ProjectiveCutsProbe` は `projective_quotas` の結果を二つの加法局所上限付きの割当へつなぎ、外側ラベルcardも独立検証。 | 旧 `ProjectiveNumerical` は回収していない。新しい薄い source で geometryを再実装せずに `ProjectiveFromP` を消費する。再生の到達点は表の後に記載。 |

## 狭幅3欄とPaperRows child
`LeanWave29/Terminal/Middle/ClosureIndex/{PROJECT_ORDER,PROJECT_IMPORTS.tsv,PROJECT_SOURCE_SHA256.0–2,PROJECT_OBJECT_SHA256.0–2}` は894モジュールの歴史的manifest。plain .lean だけでなく tar parts と split-gzip を復元して **893/894 source sha一致**。fresh K の数ではない。19 ambiguous、641 NOT_INDEXEDとは異なる母集団。`ThirdPhysicalTable105` の同名は Addendum Checked を採用（Draftとの差はコメント／診断のみ、型と本文は一致）。
 
未取得は `MidSplitPermCases.lean` SHA256 0fee6b3f72b9a8c573c067350ce09d72e27aa5c4f02c242c3c28ad7f1d657a93。`MidLowerSparse` の用途は `SplitPerm.grid_keys hs (Or.inl hx)` / `(Or.inr hx)`。元の幾何を作らずに次の薄い置換候補（未ビルド）がある。
```lean
-- namespace RectangularH3.Packet.SplitPerm
theorem grid_keys {a b c : ℕ} (hs : Strict a b c)
    (h : Flow.InList data0 a b c ∨ Flow.InList data1 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h0 | h1
  · exact grid_list ((Nat.zero_le b).trans_lt hs.ordered₂) verified0 h0
  · exact grid_list ((Nat.zero_le b).trans_lt hs.ordered₂) verified1 h1
```
4 import は `MidSplitPerm{Gate,Data0,Data1}` と `MidSplitExtra`。最後は別用途の `Split.grid_more` も供給。Middleの小・上34・上35に `Packet.Lower26.smallLower`、`SplitBatch27.Narrow.smallUpper34`、`SplitBatch27.Upper35.smallUpper35` を同じ厳密ガードで渡す。GridSpanしか返さない版なら `complex_of_grid`。 `literal_child_iff_paperRows m` の .mpr に既存10欄の `PaperRows child` を供給。これはhistorical Kがある狭幅の復元と L1の統合型。今回894全部の再生や `PaperRows` 全入力を供給したとはしない。

## PROJECTIVE の比較：正確な原本 vs 最小置換
到達可能なGit履歴、公開main/Wave36、アーカイブの `DEPENDENCIES.tsv` と checker logs を照合。`ProjectiveNumerical.lean` の旧 pin は SHA256 63392ef41330fdc50846c38fbf97d1c9de6b9c422f38c652a910690fd7ad8a07、ステージ label `preceding-differential`、過去ビルド2.223秒／replay 2.386秒。元の本文を回収できていない。元の CapacityP の厳密な定義も当て推量で復元しない。
 
置換は `ProjectiveFromP.projective_differential_from_P` の入力を供給するだけ。`Anchor k` は Option(Fin(k−1))、`Tail a k` は Fin(a−k)、`Outside a q j` と `QBlock q j` の濃度の和が a。`Fintype.equivOfCardEq`、`Function.Embedding.nonempty_of_card_le`、`Nat.sub_add_cancel`、`Finset.sum_add_distrib`。除外添字 `{j : Fin b // j ≠ i}` は `Fintype.equivFin` で整数割当の既存 `projective_quotas` に移し、sum_comp で戻す。二つの加法上限を保つので負の cap を Nat の飽和差で許さない。`QuotasP` の宇宙は `I : Type`（初回 `Type*` は拒否）。新しい署名の独立再生と、108/142の元の消費側の再生を別に記録。元のファイルのhash一致とは扱わない。143は実同一基点の record derivative と費用を別に要求。

## 他の残余の具体的短縮
- early/firstAxes：4軸全域、短軸、既存第三ギャップを先にdispatch。`ThirdPhysicalTable105` の時代差は上で解決。原証明の SIX_ONE の同一receiverだけ残す。
- smallDeficit：`SmallDeficit87.exact_split` で short/E≤L+6 の重複実装は不要。LongSecond/Third の整数選択と実証明を分け、元のSECOND/THIRDの幾何を再開発しない。
- outer/largeFirst/smallWide：先に既知の wide/divisibility/rates の終端と corrected stationary。`OuterNearReceiverFrame59` の実 P と左関係、`FourierActualWord132` の同じ実 profile、206 の actual charge callback は重いまま。閾値から実記録が出たとはしない。
- BRAID：試験済み BraidProbe を最後に置く。Jと実列結合、hrows/hzero が入口。Laurentのpoleを X^v d(X) に分け d(0)≠0、帰結は既存正規化へ。三型のCUBEROOT仮定は照合残り、抽象接続のKでは閉じない。
- CENTERED Hall/positive：paired checker の正しさをHallへ輸送しない。元の grouped anchor transport と `Packet/Matching` canonicalを利用する。

公式包装512KiB/1200秒/1800秒への適合は未測定。旧狭幅だけで展開ソースは数百MBなので、historical 894 をそのまま提出できると仮定しない。最終的に既存child＋宣言単位の使用部分＋packed arithmetic。下記タイムはスクラッチ単機で、全proofの見積ではない。

## 再生結果：108 と 142 の入口
- ProjectiveNumerical.lean.txt は新規の5,181バイトの薄い置換であり、旧 pin そのものではない。元の `ProjectiveFromP` 以降を再生し、旧 consumer `ProjectiveDominant`、`ProjectiveRadialChart108`、`ProjectiveRadialDense108`、`ProjectiveRadialActual108`、`ProjectiveDominantAfterRadials108` を**ソース変更なし**で厳格Leanと独立カーネルに通した。cuts版は新しい `CapacityP` から `QuotasP` を供給できることまで。各領域の元の数値条件からこの新しい `CapacityP` を供給できるかは別の接続で、旧定義と同値とは主張しない。原稿から既に `QuotasP` が出る場合は、検証済みの _of_P を優先する。
- Projective142InputProbe.lean.txt：108 の `ProjectiveDescended` の**同じ** es, eb, Y を保ち、sel = ownerSel eb と型が合う completion の同値を、`Fintype.equivOfCardEq` で構成した。H = Anchor k、L = Tail a k、C = Fin b、R = Σ j Outside a q j、W = Fin E。仮定は 1≤k、k≤a、k+E≤a*b。hDense を再量化・再証明しない。142 の残りの実基点側の供給口は `hRank`、`b.good d`、`hLong`、`hDef`、`hOutside`。この試験では供給したとは扱わない。
- 142 全体の再生は `ProjectiveRecordFrameWitness142` が import する `ProjectiveNormalizedFrame142.lean` が未回収で停止。前者の行列完備化だけは、前者の本文を変えずに mathlib の `Matrix.ToLin`、`Matrix.NonsingularInverse`、`Matrix.ColumnRowPartitioned` だけに置き直して独立検証済み（ProjectiveFrameOnlyProbe）。したがって行列完備化は失われた依存の再実装を待たない。後段の `ProjectiveAlignedRecordWitness142` は `NormalizedFrameData142` 自体を利用するため、新しい薄いimportだけで済むとはしない。
- 最優先の次手：142の正規化フレームを取得して最後の同一記録のconsumerを再生。並行して `MidSplitPermCases` の最小置換を狭幅 closure で検証。CORE_FANS は同一seedで hRead/hSections を供給するファイルを先に小さく独立チェックする。CENTERED は実マスクと既存 `Plan.paint` の定義的対応を1受信先で固定してから有限全域へ展開する。

## 解消した重さと残る分類
- PROJECTIVE 数値→108は原数学を新規に形式化するL3ではなく、実試験済みのL1/L2アダプタ。108の密度と142入口の同値もL1。正規化フレームを含む実142および143は未確認。
- Eleven の実arcを作る局所解析は再実装不要。実rank/余法線の入力が同じという条件のもと、351→294→605はL1/L2試験済み。297/549および同一実記録支配性はこの結果に含めない。
- CORE_FANSの商への因子化そのものはL1/L2。物理的な hRead/hSections と595の基底座標を結ぶ実接続は未確認。CENTEREDの重複算定はソートを形式化せずL2の証明書検査へ。全域のPlan受理は残存。
- 狭幅3欄の既存終端は旧検証を再利用。今回の closure 照合は入手性の改善であり、3欄全体の再検証は未実施。BRAID・largeFirst・early・firstAxes・smallDeficit・smallWide・outer は前の接続監査を維持し、上の整理以外は新しい実検証の合格を計上しない。
- この差分で公式H3全域の被覆が拡大したとは主張しない。L4は取得や型接続の未確認であり、L5（数学的欠落）への変更はない。本番実装・担当変更・新規公式reduction・公式提出はなし。
