import NodalIndependent
import NodalGeneric

/-! Realize the difference functionals as the two arms of genuine product
points, and transfer the direct sum property to arbitrary label sets. -/
namespace RectangularH3.Nodal
noncomputable section

variable {n m w : ℕ}

def atom {d : ℕ} (u v : Fin d) : ℂ := if u = v then 1 else 0

def coeff (i : Fin (n+2)) (j : Fin m) (v : Fin (n+3)) : ℂ :=
  atom i.succ v - node j * atom i.castSucc v

def Xlist (p : Lab n m) (v : Fin (n+3)) : ℂ :=
  coeff p.1 p.2 v -
    if p.1 = 1 then node (finRotate m p.2) * coeff 0 p.2 v else 0

def Ylist (p : Lab n m) (v : Fin (m+1)) : ℂ :=
  atom p.2.succ v - node p.1 * atom 0 v

theorem coeff_dot (i : Fin (n+2)) (j : Fin m) (u : Fin (n+3) → ℂ) :
    ∑ v, coeff i j v * u v = delta u i j := by
  simp [coeff,atom,sub_mul,Finset.sum_sub_distrib,ite_mul,delta]

theorem X_dot (p : Lab n m) (u : Fin (n+3) → ℂ) :
    ∑ v, Xlist p v * u v = diff u p.1 p.2 := by
  unfold Xlist diff
  by_cases h : p.1 = 1
  · simp only [if_pos h,sub_mul,Finset.sum_sub_distrib,coeff_dot,mul_assoc,
      ← Finset.mul_sum]
  · simp only [if_neg h,sub_zero,coeff_dot]

theorem Y_dot (p : Lab n m) (u : Fin (m+1) → ℂ) :
    ∑ v, Ylist p v * u v = u p.2.succ - node p.1 * u 0 := by
  simp [Ylist,atom,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem direct_nodal (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m) :
    Direct (marked (n := n) h) Xlist Ylist := by
  intro F hF hsum
  apply independent h ha hm F _ hsum
  intro p
  obtain ⟨hr,hx,hy⟩ := hF p
  constructor
  · intro i j
    have he := hr (i,j)
    simp only [X_dot,Y_dot] at he
    exact sub_eq_zero.mp he
  · intro i
    have he := hx i
    rw [Y_dot _ (fun j => F p j i)] at he
    exact sub_eq_zero.mp he
  · intro j
    simpa only [X_dot] using hy j

theorem direct_list {U T : Type*} [Fintype U] [Fintype T] (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m)
    (hc : Fintype.card U = (n+2)*m) (s : T ↪ U)
    (ht : Fintype.card T ≤ w+m) :
    ∃ x : U → Fin (n+3) → ℂ, ∃ y : U → Fin (m+1) → ℂ, Direct s x y := by
  let e : U ≃ Lab n m := Fintype.equivOfCardEq (by simp [Lab,hc])
  apply direct_transport (direct_nodal h ha hm) e s
  simpa only [Fintype.card_sum,Fintype.card_fin] using ht

end
#print axioms direct_nodal
#print axioms direct_list
end RectangularH3.Nodal
