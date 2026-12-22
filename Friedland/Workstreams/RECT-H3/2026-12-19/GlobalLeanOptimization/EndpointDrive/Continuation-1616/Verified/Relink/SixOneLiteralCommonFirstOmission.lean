import SixOneOnesJointSpecialization
import SixOneCommonFirstPivot
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function
open scoped BigOperators
noncomputable section

theorem literal_common_first_projector_surj
    {J : Type*} [Fintype J] [Nonempty J] {k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) J ℂ)
    (hh : ∀ v, ∃ x : J → ℂ, (∑ j,x j)=0 ∧ H.mulVec x=v) :
    Surjective (Matrix.of fun a j => commonFirstU H j a).mulVec ∧
      Surjective (Matrix.of fun a j => commonFirstV H j a).mulVec := by
  classical
  let j₀ := Classical.choice (inferInstance : Nonempty J)
  have hs (v : (Fin k ⊕ Fin l) → ℂ) (a : ℂ) :
      ∃ x : J → ℂ, (∑ j,x j)=a ∧ H.mulVec x=v := by
    let y : J → ℂ := Pi.single j₀ a
    obtain ⟨z,hz,hv⟩ := hh (v-H.mulVec y)
    refine ⟨z+y,?_ ,?_⟩
    · simp [Finset.sum_add_distrib,hz,y]
    · rw [Matrix.mulVec_add,hv,sub_add_cancel]
  constructor
  · intro v
    let w : Fin k ⊕ Fin l → ℂ := Sum.elim (fun j => v j.succ) (fun _ => 0)
    obtain ⟨x,hx,hw⟩ := hs w (v 0)
    refine ⟨x,?_⟩
    funext r
    refine Fin.cases ?_ (fun a => ?_) r
    · simpa [Matrix.mulVec,dotProduct,commonFirstU] using hx
    · exact congrFun hw (Sum.inl a)
  · intro v
    let w : Fin k ⊕ Fin l → ℂ := Sum.elim (fun _ => 0) (fun j => v j.succ)
    obtain ⟨x,hx,hw⟩ := hs w (v 0)
    refine ⟨x,?_⟩
    funext r
    refine Fin.cases ?_ (fun a => ?_) r
    · simpa [Matrix.mulVec,dotProduct,commonFirstV] using hx
    · exact congrFun hw (Sum.inr a)

def literal_common_first_deleted {J N : Type*} {k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) J ℂ) (e : Option N ≃ J) :
    Matrix (Fin k ⊕ Fin l) N ℂ :=
  Matrix.of fun r j => H r (e (some j)) - H r (e none)

theorem literal_common_first_deleted_onto_kernel
    {J N : Type*} [Fintype J] [Fintype N] {k l : ℕ}
    (H : Matrix (Fin k ⊕ Fin l) J ℂ) (W : J → ℂ) (e : Option N ≃ J)
    (hW : ∑ j,W j=0)
    (honto : ∀ v, ∃ x : J → ℂ, (∑ j,x j)=0 ∧ H.mulVec x=v)
    (hker : ∀ x : J → ℂ, (∑ j,x j)=0 →
      (H.mulVec x=0 ↔ ∃ a : ℂ, x=a • W)) :
    Surjective (literal_common_first_deleted H e).mulVec ∧
    ∀ x : N → ℂ, (literal_common_first_deleted H e).mulVec x=0 ↔
      ∃ a : ℂ, x = a • (fun j => W (e (some j))) := by
  classical
  let restore (x : N → ℂ) (q : J) := (e.symm q).elim (-∑ j,x j) x
  have hsum (x : N → ℂ) : ∑ q, restore x q=0 := by
    rw [← e.sum_comp, Fintype.sum_option]
    simp [restore]
  have hex (x : N → ℂ) (j : N) : restore x (e (some j)) = x j := by
    simp [restore]
  have hid (y : J → ℂ) (hy : ∑ q,y q=0) : restore (fun j => y (e (some j))) = y := by
    rw [← e.sum_comp,Fintype.sum_option] at hy
    funext q
    obtain ⟨a,rfl⟩ := e.surjective q
    cases a with
    | none =>
      have hh : -(∑ j : N, y (e (some j))) = y (e none) := by linear_combination -hy
      simpa [restore] using hh
    | some j => exact hex _ j
  have hM (x : N → ℂ) : (literal_common_first_deleted H e).mulVec x = H.mulVec (restore x) := by
    funext r
    simp only [Matrix.mulVec,dotProduct,literal_common_first_deleted,Matrix.of_apply,sub_mul,
      Finset.sum_sub_distrib]
    rw [← e.sum_comp,Fintype.sum_option]
    simp only [restore,Equiv.symm_apply_apply,Option.elim, mul_neg]
    rw [Finset.mul_sum]
    ring
  refine ⟨?_,fun x => ?_⟩
  · intro v
    obtain ⟨y,hy,he⟩ := honto v
    exact ⟨fun j => y (e (some j)),by rw [hM,hid _ hy,he]⟩
  · rw [hM,hker _ (hsum x)]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,funext fun j => (hex x j).symm.trans (congrFun ha (e (some j)))⟩
    · rintro ⟨a,rfl⟩
      have ha : ∑ q, (a • W) q = 0 := by
        simp [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hW]
      exact ⟨a,hid _ ha⟩
end
end RectangularH3.FirstAxes.SixOne
