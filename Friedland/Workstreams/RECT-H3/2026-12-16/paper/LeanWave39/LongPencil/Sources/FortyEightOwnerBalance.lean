import FortyEightOwnerLabels
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Balanced placement of all r genuine radial labels into b columns.
The quotient dimensions are q and q+1. No divisibility is required. -/
namespace RectangularH3.FortyEight
open Module Finset
noncomputable section
variable {a b E r : ℕ} {K : Type*} [Field K]

def quota (b E : ℕ) (i : Fin b) : ℕ := E/b + if i.val < E%b then 1 else 0

def count (a b E : ℕ) (i : Fin b) : ℕ := a - quota b E i

theorem quota_sum (hb : 0 < b) : ∑ i : Fin b, quota b E i = E := by
  let z : Fin b := ⟨E%b,Nat.mod_lt _ hb⟩
  have hs : univ.filter (fun i : Fin b => i.val < E%b) = Iio z := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    rfl
  unfold quota
  rw [sum_add_distrib,Finset.sum_boole,hs,Fin.card_Iio,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,Nat.cast_id]
  exact Nat.div_add_mod E b

theorem quota_bound (hb : 0 < b) (hE : E < a*b) (i : Fin b) :
    quota b E i ≤ a := by
  have hx := (Nat.div_lt_iff_lt_mul hb).mpr hE
  unfold quota
  split <;> omega

theorem count_bound (hb : 0 < b) (hE : E < a*b) (i : Fin b) :
    count a b E i + E/b ≤ a := by
  have h := quota_bound hb hE i
  have hlo : E/b ≤ quota b E i := Nat.le_add_right _ _
  unfold count
  omega

theorem count_card (hb : 0 < b) (hr : 0 < r) (hE : E+r = a*b) :
    Fintype.card (OwnerLabels (count a b E)) = Fintype.card (Fin r) := by
  have h : ∑ i, (count a b E i + quota b E i) = ∑ _i : Fin b, a :=
    sum_congr rfl fun i _ => Nat.sub_add_cancel (quota_bound hb (by omega) i)
  rw [sum_add_distrib,quota_sum hb,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm b a] at h
  simp only [OwnerLabels,Fintype.card_sigma,Fintype.card_fin]
  omega

theorem owner_li {p : ℕ} (A : Matrix (Fin p) (Fin a) K)
    (hp : p ≤ a) (hA : finrank K (ownerPlane A) = a-p) : LinearIndependent K A.row := by
  have ht := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span K (Set.range A.row))
  rw [finrank_pi,Fintype.card_fin] at ht
  rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin]
  change p = finrank K (Submodule.span K (Set.range A.row))
  unfold ownerPlane at hA
  omega

def radial (p : Fin b → ℕ) (e : OwnerLabels p ↪ Fin r) (x : Fin r × Fin a → K)
    (t : OwnerLabels p) : Fin a × Fin b → K :=
  fun k => x (e t,k.1) * (if k.2 = t.1 then 1 else 0)

theorem radial_independent (p : Fin b → ℕ) (e : OwnerLabels p ↪ Fin r)
    (x : Fin r × Fin a → K) (hp : ∀ i, p i ≤ a)
    (h : ∀ i, finrank K (ownerPlane (actualOwners p e x i)) = a-p i) :
    LinearIndependent K (radial p e x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  rcases t with ⟨i,j⟩
  apply (Fintype.linearIndependent_iff.mp
    (owner_li (actualOwners p e x i) (hp i) (h i))) (fun k => c ⟨i,k⟩) _ j
  funext u
  have H := congrFun hc (u,i)
  rw [Finset.sum_apply,Fintype.sum_sigma] at H
  rw [sum_eq_single_of_mem i (mem_univ i)] at H
  · simpa [Finset.sum_apply,radial,actualOwners] using H
  · intro z _ hne
    apply sum_eq_zero
    intro k _
    simp [radial,Ne.symm hne]

#print axioms count_card
#print axioms radial_independent
end
end RectangularH3.FortyEight
