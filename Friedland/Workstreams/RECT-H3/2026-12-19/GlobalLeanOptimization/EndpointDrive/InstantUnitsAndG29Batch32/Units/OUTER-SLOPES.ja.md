# Instant 独立課題: OUTER の実ラベル上の傾き・速度を供給

対象は `RectangularH3.PaperOuter44.Receiver` の既存 `OuterNearSlopeChoice` と `OuterNearCollisionSites` を使う、選択した第三軸グループ1個だけ。記号 B は物理中軸幅、M は部分ドナー h のラベル数、K_g は部分受信先 g=h+3 の中軸商次元、K_f は全行先 f=h+1 の中軸商次元、I はグループの評価ラベル添字、W は d=M−K_f 個の standing band、R は全体ラベル数。グループ外は同じ物理 source ラベル列に含める。実各添字を置き換えない。

## 実装する正確な型
```lean
import OuterNearCollisionSites
import OuterNearSlopeChoice

namespace RectangularH3.PaperOuter44.Receiver
open Matrix
theorem near_literal_slope_witness {I W : Type} [Fintype I] [Fintype W]
    [DecidableEq I] [DecidableEq W] {M : ℕ}
    (e : NearSites I W ↪ Fin M) :
    ∃ (s v : Fin M → ℂ) (t : I → ℂ) (c₀ : W → ℂ) (ε : ℂ),
      Function.Injective s ∧ ε ≠ 0 ∧
      (∀ i, s ((literalSites e).evaluation i)=t i) ∧
      (∀ w i, s ((literalSites e).privateLabel w i)=t i+c₀ w*ε) ∧
      (∀ i, v ((literalSites e).evaluation i)=0) ∧
      (∀ w i, v ((literalSites e).privateLabel w i)=1) ∧
      (collisionMinor t c₀ ε).det≠0 := by ...
```
`NearSites I W=(I ⊕ (W×I)) ⊕ W`。3種類の実座標 eval=e(inl(inl i)), private=e(inl(inr(w,i))), anchor=e(inr w)。元ラベル j の base slope は通常 j、eval と private の同じ i だけ base を e(eval i) に共有。方向係数は private で 1+(Fintype.equivFin W w).val、その他0。速度は private 1、eval 0、その他は0可。複素 cast injectivity を使い、(base slope,direction) の組が異なることは e と quotient の添字を case で判別する。 `Function.extend` は使ってよいが、outside-e の default slope は一定でなく j にする。これらを `near_collision_minor_with_actual_slopes` に渡して同一 ε を選ぶ。独立に取得した二つの ε を使わない。

## 接続先・境界
入力 e は `near_sites_from_budget`、middle probe は `literal_probe_selected` / `literal_probe_anchor`、同じ全所有行の消去は `literal_full_owner_charge`。群の小行列は `collision_actual_selected_onto` へ。A₀と補正行・第三軸 probe T を物理行から構成すること、他群・全受信先の普通行補完・共通openはこの課題の外。無条件 GridSpan を主張しない。 `Strict` や丸めを再検証しない。

固定 Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。ソース再利用・標準公理のみ、sorry/admit/native_decide不可。返却は単一ソースと exact theorem type、strict および独立 leanchecker ログ（未実行なら明示）。提供者側では `replay210.sh OuterNearLiteralSlopeWitness` の既存ロックとメモリ条件を維持する。
