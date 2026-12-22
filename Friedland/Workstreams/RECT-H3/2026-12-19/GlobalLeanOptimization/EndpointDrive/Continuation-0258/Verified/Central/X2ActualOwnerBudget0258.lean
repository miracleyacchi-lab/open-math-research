import X2PaperOriginalLabels2159
namespace RectangularH3.X2
open RectangularH3.EarlyTransport46
open scoped BigOperators

/-- These are the original balanced owners, not separately rounded local blocks.
The strict uniform upper bound is sufficient, not used as an equivalence. -/
theorem x2_actual_owner_budget0258 {a b R : ℕ} (ha : 0<a)
    (G : Equiv.Perm (Fin a)) (hD : a*(b+2)≤2*R) :
    let M:=balancedOwner100 a R
    let d:=fun u=>M u+M (finRotate a u)-b
    let out:=G.trans (finRotate a)
    (∀u,2≤d u) ∧
    ((∀u,d u<b-M (out u)) ↔ (∀u,M u+M (finRotate a u)+M (out u)<2*b)) ∧
    ((2*R)/a+R/a+2<2*b → (∀u,d u<b-M (out u))) := by
  intro M d out
  have hq : b+2≤(2*R)/a := (Nat.le_div_iff_mul_le ha).2 (by rwa [Nat.mul_comm])
  have hpair (u : Fin a) : (2*R)/a≤M u+M (finRotate a u) ∧
      M u+M (finRotate a u)≤(2*R)/a+1 :=
    balanced_owner_pair_bounds100 ha (R:=R) u
  have hd (u : Fin a) : 2≤d u := by
    have hh := (hpair u).1
    change 2≤M u+M (finRotate a u)-b
    omega
  refine ⟨hd,?_,?_⟩
  · constructor <;> intro h u
    · have h1 := h u
      have h2 := hd u
      change 2≤M u+M (finRotate a u)-b at h2
      change M u+M (finRotate a u)-b < b-M (out u) at h1
      omega
    · have h1 := h u
      have h2 := hd u
      change 2≤M u+M (finRotate a u)-b at h2
      change M u+M (finRotate a u)-b < b-M (out u)
      omega
  · intro h u
    have h1 := (hpair u).2
    have h2 := (balanced_owner_bounds100 ha (R:=R) (out u)).2
    have h3 := hd u
    change M (out u)≤R/a+1 at h2
    change 2≤M u+M (finRotate a u)-b at h3
    change M u+M (finRotate a u)-b<b-M (out u)
    omega
#print axioms x2_actual_owner_budget0258
end RectangularH3.X2
