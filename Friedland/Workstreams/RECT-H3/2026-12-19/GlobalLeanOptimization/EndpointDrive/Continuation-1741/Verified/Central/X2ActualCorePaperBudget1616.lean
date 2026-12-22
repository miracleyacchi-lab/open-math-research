import X2LiteralUnusedLabelBudget1521
import X2H0Card0134

namespace RectangularH3.X2
open RectangularH3.X1 Module
variable {K G I J : Type*} [Field K] [Fintype G] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀ u,Fintype (B u)] [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]
variable [∀ u,Fintype (W u)] [∀ u,Fintype (WP u)] [∀ u,Fintype (WC u)]
variable [Fintype I] [Fintype J]

/-- The real H0 rank and the original label counts give both Hall budgets.
Only the finite paper equalities and the actual literal core rank are
inputs; no separate count for an artificial ambient quotient is used. -/
theorem actual_core_paper_budget1616
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (g p i j : G) (r δ σ : ℕ)
    (hig : i≠g) (hip : i≠p) (hjg : j≠g) (hjp : j≠p) (hij : i≠j)
    (he : Fintype.card (T i)≤1) (hr : r≤Fintype.card (W i))
    (hzero : Fintype.card (T i)=0 → r=0)
    (hwp : Fintype.card (WP i)=Fintype.card (W i)-r)
    (hRank : finrank K (Submodule.span K (Set.range (A.core i j))) =
      Fintype.card (PrimaryMark0134 (B i) (T i) (W i) (WP i)) +
      Fintype.card (SecondaryMark0134 (Q j) (T j) (W j) (WC j)))
    (h78 : ((Fintype.card (B i)+Fintype.card (T i))*(Fintype.card (W i)+1)-r) +
      (Fintype.card (Q j)*(Fintype.card (W j)+1)+Fintype.card (T j)*(Fintype.card (WC j)+1)) + δ =
        Fintype.card I * Fintype.card J)
    (h75 : δ + σ +
      (Fintype.card (B i)+Fintype.card (T i)+Fintype.card (Q j)+Fintype.card (T j)) =
      ∑ u∈(Finset.univ.erase g).erase p,
        (Fintype.card (B u)+Fintype.card (Q u)+Fintype.card (T u)))
    (hK : (Fintype.card G-3)*Fintype.card I≤δ) :
    let H0 := Submodule.span K (Set.range (A.core i j))
    finrank K ((I×J→K) ⧸ H0)=δ ∧
    (Fintype.card G-3)*Fintype.card I≤finrank K ((I×J→K) ⧸ H0) ∧
    finrank K ((I×J→K) ⧸ H0)≤
      (paperBasicRoster1521 B g p i).card+(paperExtraRoster1521 Q T g p i j).card := by
  intro H0
  have hR : finrank K H0 =
      ((Fintype.card (B i)+Fintype.card (T i))*(Fintype.card (W i)+1)-r) +
      (Fintype.card (Q j)*(Fintype.card (W j)+1)+Fintype.card (T j)*(Fintype.card (WC j)+1)) := by
    rw [show finrank K H0 = _ from hRank,primary_count_equation78_0134 r he hr hzero hwp,
      secondary_card0134]
  have hd := H0.finrank_quotient_add_finrank
  rw [hR,Module.finrank_fintype_fun_eq_card,Fintype.card_prod] at hd
  have hC := exact_paper_unused_label_count1521 (B:=B) (Q:=Q) (T:=T) g p i j hig hip hjg hjp hij
  have hsize : finrank K ((I×J→K) ⧸ H0)=δ := by omega
  exact ⟨hsize,hsize.symm ▸ hK,by omega⟩

#print axioms actual_core_paper_budget1616
end RectangularH3.X2
