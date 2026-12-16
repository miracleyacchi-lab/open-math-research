import OverlapWitness
import SwapCapacity
import OddPairOnly

/-! Reindex the actual overlapping normal witness to the ordinary integer
format, without changing the placement of the common labels. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {A B R A' B' R' S J : Type*}
variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype S]

theorem gale_relabel (eA : A' ≃ A) (eB : B' ≃ B) (eR : R' ≃ R)
    {s : S → R} {M : J → S → ℂ} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : GaleDirect s M x y) :
    GaleDirect (eR.symm ∘ s) M (fun p a => x (eR p) (eA a)) (fun p b => y (eR p) (eB b)) := by
  intro F hF hsum p
  let F' (t : S) (j : B) (i : A) := F t (eB.symm j) (eA.symm i)
  have hF' (t : S) : Ann x y (s t) (F' t) := by
    have hT : Ann (fun q => x (eR q) ∘ eA) (fun q => y (eR q) ∘ eB)
        (eR.symm (s t)) (F t) := hF t
    obtain ⟨hr,ha,hb⟩ := Packing.ann_relabel eA eB hT
    refine ⟨fun q => ?_,?_,?_⟩
    · simpa only [F',Equiv.apply_symm_apply] using hr (eR.symm q)
    · simpa only [F',Equiv.apply_symm_apply] using ha
    · simpa only [F',Equiv.apply_symm_apply] using hb
  have hsum' (r : J) (j : B) (i : A) : ∑ t, M r t * F' t j i = 0 :=
    hsum r (eB.symm j) (eA.symm i)
  funext j i
  simpa only [F',Equiv.symm_apply_apply,Pi.zero_apply] using
    congrFun (congrFun (h F' hF' hsum' p) (eB j)) (eA i)

end
end RectangularH3.Gale

namespace RectangularH3.Four
open Nodal Model TwoReadout SwapChart
noncomputable section

theorem odd_overlap_large {a b c m : ℕ} (h : Strict a b c) (ha : 5 ≤ a)
    (hE : deficit a b c = L a b + 2) (hab : a+b = 2*m+1) (hm : 9 ≤ m)
    (hbwide : m+2 ≤ b) :
    ∃ x y : ℕ, x+y+2=m ∧ ∃ e : Duplicated x y → Fin (expected a b c),
      ∃ X : Fin (expected a b c) → Fin a → ℂ,
        ∃ Y : Fin (expected a b c) → Fin b → ℂ, Gale.GaleDirect e overlapCharge X Y := by
  let x := (m-2)/2
  let y := m-2-x
  let n := a-5
  let r := expected a b c
  have hxy : x+y+2 = m := by dsimp [x,y]; omega
  let Q := sizesWithSpares x y b (by dsimp [x]; omega) (by dsimp [x,y]; omega)
    (by dsimp [x,y]; omega) (by dsimp [x,y]; omega) (by omega) (by omega)
  let D := Q.val
  have hd : 3 ≤ D.dim 1 := Q.property
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [x,y]; omega
  have hn : n = 2*(x+y+2)-(b+4) := by dsimp [n]; omega
  obtain ⟨g,hg,hr⟩ := common_chart D hx hy hd
  obtain ⟨Z,hZ⟩ := actual_overlap D hx hy hd hn hg hr
  let M := oldModel D hx hy hn g
  have hL : L a b = 2*m-1 := by unfold L; omega
  have hE' : deficit a b c = 2*m+1 := by omega
  have hsum : a*b = r+(2*m+1) := by
    unfold deficit at hE'
    change _ - r = _ at hE'
    omega
  have hcard : Fintype.card (AppLabels M) = r := by
    change Fintype.card (FreeLabels M) = r
    rw [card_free_labels,card_labels,D.cardCols]
    have hn' : a = n+5 := by dsimp [n]; omega
    have hb : 4 ≤ b := (by omega : 4 ≤ a).trans h.ordered₁
    have hb_eq : b=(b-4)+4 := by omega
    have hEq : (n+5)*((b-4)+4) =
        ((b-4)+4 + ((b-4)+3) + (b-4) + 1 + n*((b-4)+3) + ((b-4)+3)) +
          ((n+5)+((b-4)+4)) := by ring
    have hEq' : a*b =
        (b+(b-1)+(b-4)+1+n*(b-1)+(b-1))+(a+b) := by
      rwa [← hn',← hb_eq,show (b-4)+3=b-1 by omega] at hEq
    omega
  let eR : Fin r ≃ AppLabels M := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let eA : Fin a ≃ AppAx n := Fintype.equivOfCardEq (by
    change Fintype.card (Fin a) = Fintype.card ((Fin 4 ⊕ Fin n) ⊕ Unit)
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
    dsimp [n]
    omega)
  let eB : Fin b ≃ D.Cols := Fintype.equivOfCardEq (by simp [D.cardCols])
  refine ⟨x,y,hxy,eR.symm ∘ overlapLabel D hx hy hd hn (g := g),
    fun i a => Z.pairX (eR i) (eA a),fun i b => Z.pairY (eR i) (eB b),?_⟩
  exact Gale.gale_relabel eA eB eR hZ

#print axioms odd_overlap_large
end
end RectangularH3.Four
