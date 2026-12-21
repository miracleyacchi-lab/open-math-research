import GaleSparseArms1522
namespace RectangularH3.Gale
open Matrix
open scoped BigOperators
variable {Q W A B E R : Type*} [Fintype W] [DecidableEq W]
  [DecidableEq A] [DecidableEq B]
def supportRowFiber1522 (e : Q ⊕ W ≃ B × A) (a : A) : Finset W :=
  Finset.univ.filter (fun w => (e (.inr w)).2 = a)

def supportColFiber1522 (e : Q ⊕ W ≃ B × A) (b : B) : Finset W :=
  Finset.univ.filter (fun w => (e (.inr w)).1 = b)

omit [DecidableEq W] in
theorem supportArm_fibers1522 (e : Q ⊕ W ≃ B × A) (N : Matrix W E GaleF1422)
    (x : R → A → ℤ) (y : R → B → ℤ) (r : R) (row : A ⊕ B) (k : E) :
    supportArm1522 e N x y r row k =
      row.elim (fun a => ∑ w ∈ supportRowFiber1522 e a,
        (y r (e (.inr w)).1 : GaleF1422) * N w k)
        (fun b => ∑ w ∈ supportColFiber1522 e b,
        (x r (e (.inr w)).2 : GaleF1422) * N w k) := by
  cases row with
  | inl a => simp only [supportArm1522, Sum.elim_inl, supportRowFiber1522, Finset.sum_filter]
  | inr b => simp only [supportArm1522, Sum.elim_inr, supportColFiber1522, Finset.sum_filter]

omit [DecidableEq W] in
/-- A precomputed short list may be used if it enumerates exactly the same fiber. -/
theorem supportArm_list1522 (e : Q ⊕ W ≃ B × A) (N : Matrix W E GaleF1422)
    (x : R → A → ℤ) (y : R → B → ℤ) (r : R) (row : A ⊕ B) (k : E)
    (xr : A → List W) (yr : B → List W)
    [DecidableEq W]
    (hx : ∀ a, (xr a).toFinset = supportRowFiber1522 e a)
    (hy : ∀ b, (yr b).toFinset = supportColFiber1522 e b)
    (hnx : ∀ a, (xr a).Nodup) (hny : ∀ b, (yr b).Nodup) :
    supportArm1522 e N x y r row k =
      row.elim (fun a => ((xr a).map (fun w =>
        (y r (e (.inr w)).1 : GaleF1422) * N w k)).sum)
        (fun b => ((yr b).map (fun w =>
        (x r (e (.inr w)).2 : GaleF1422) * N w k)).sum) := by
  rw [supportArm_fibers1522]
  cases row with
  | inl a =>
      simp only [Sum.elim_inl]
      rw [← hx, List.sum_toFinset _ (hnx a)]
  | inr b =>
      simp only [Sum.elim_inr]
      rw [← hy, List.sum_toFinset _ (hny b)]

#print axioms supportArm_fibers1522
#print axioms supportArm_list1522
end RectangularH3.Gale
