import EarlyPureNumericGrid102
import ThirdAllocationArithmeticBridgeNext

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def eQuotaAlt1858 (n x y : ℕ) (i : Fin (n*2)) : ℕ :=
  if i.val % 2 = 0 then x else y

private theorem sum_eQuotaAlt1858 (n x y : ℕ) :
    (∑ i : Fin (n*2), eQuotaAlt1858 n x y i) = n*(x+y) := by
  calc
    _ = ∑ ij : Fin n × Fin 2, eQuotaAlt1858 n x y (finProdFinEquiv ij) := by
      exact Fintype.sum_equiv (finProdFinEquiv.symm : Fin (n*2) ≃ Fin n × Fin 2)
        _ _ (by
          intro i
          exact congrArg (eQuotaAlt1858 n x y)
            ((finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n*2)).apply_symm_apply i).symm)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hh (i : Fin n) : (∑ j : Fin 2, eQuotaAlt1858 n x y (finProdFinEquiv (i,j))) = x+y := by
        rw [Fin.sum_univ_two]
        simp [eQuotaAlt1858, finProdFinEquiv]
      simp [hh]

private theorem pair_eQuotaAlt1858 (n x y : ℕ) (hn : 4≤n)
    (i : Fin (n*2)) :
    eQuotaAlt1858 n x y i + eQuotaAlt1858 n x y (finRotate (n*2) i) = x+y := by
  have hi := i.isLt
  have hh := allocRotateValue_next (by omega : 3 ≤ n*2) i
  have hpar : ((i.val+1) % (n*2)) % 2 = (i.val+1)%2 := by
    by_cases hf : i.val+1 < n*2
    · rw [Nat.mod_eq_of_lt hf]
    · have he : i.val+1 = n*2 := by omega
      rw [he,Nat.mod_self]
      omega
  simp only [eQuotaAlt1858,hh,hpar]
  by_cases h : i.val % 2=0
  · have h' : (i.val+1)%2 ≠ 0 := by omega
    simp [h,h']
  · have h' : (i.val+1)%2 = 0 := by omega
    simp [h,h',Nat.add_comm]

/-- Scalar budget for one common pure class with alternating owner loads.
No receiver rank or additional geometric witness is supplied by the caller. -/
structure EvenPureQuota1858 (n b c r m0 m1 q0 q1 : ℕ) : Prop where
  minPairs : 4 ≤ n
  ownerTotal : n*(m0+m1) = r
  quotaTotal : q0+q1 = m0+m1
  ownerRoom : max m0 m1 ≤ b
  full : b ≤ m0+m1
  axisRoom : m0+m1 < c
  size : 2*((m0+m1)-b)+1 ≤ c-(m0+m1)
  minOwn : 2*(2*((m0+m1)-b)+1) ≤ min m0 m1
  minQ : 2*(2*((m0+m1)-b)+1) ≤ min q0 q1
  hallOne : (n*2+n*2-1)*(2*((m0+m1)-b)+1)+(max m0 m1+2*max q0 q1) ≤ r
  hallTwo : (n*2+n*2-1)*(2*((m0+m1)-b)+1)+(2*max m0 m1+max q0 q1) ≤ r
  receiver0 : ((m0+m1)-b+1)*((q0+(c-(m0+m1))-1)/(c-(m0+m1))) ≤ b-m0
  receiver1 : ((m0+m1)-b+1)*((q1+(c-(m0+m1))-1)/(c-(m0+m1))) ≤ b-m1
  demand0 : ((((b-m0)*(c-(m0+m1))) : ℕ) : ℤ) - ((r-(m0+m1) : ℕ) : ℤ) ≤
    (((m0+m1)-b)*q0 : ℕ)
  demand1 : ((((b-m1)*(c-(m0+m1))) : ℕ) : ℤ) - ((r-(m0+m1) : ℕ) : ℤ) ≤
    (((m0+m1)-b)*q1 : ℕ)

theorem grid_of_even_pure_quota1858 {n b c r m0 m1 q0 q1 : ℕ}
    (h : EvenPureQuota1858 n b c r m0 m1 q0 q1) : GridSpan (n*2) b c r := by
  let a := n*2
  let M := eQuotaAlt1858 n m0 m1
  let d : Fin a → Unit := fun _ => ()
  let Q : Unit → Fin a → ℕ := fun _ => eQuotaAlt1858 n q0 q1
  let N : Unit → ℕ := fun _ => a
  let w : Unit → ℕ := fun _ => m0+m1-b
  let Smax : Unit → ℕ := fun _ => max m0 m1
  let Qmax : Unit → ℕ := fun _ => max q0 q1
  let cls : ∀ j, Fin (N j) ≃ {i : Fin a // d i = j} := fun j =>
    { toFun := fun i => ⟨i, by cases j; rfl⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hn := h.minPairs
  have hA : 8 ≤ a := by dsimp [a]; omega
  have hM : (∑ i, M i) = r := (sum_eQuotaAlt1858 ..).trans h.ownerTotal
  have hQ : ∀ j, (∑ i, Q j i) = r := fun _ =>
    (sum_eQuotaAlt1858 ..).trans (by rw [h.quotaTotal,h.ownerTotal])
  have hPair (i : Fin a) : M i + M (finRotate a i) = m0+m1 :=
    pair_eQuotaAlt1858 n m0 m1 hn i
  have hPrev (i : Fin a) : M i + M ((finRotate a).symm i) = m0+m1 := by
    simpa only [Equiv.apply_symm_apply,Nat.add_comm] using hPair ((finRotate a).symm i)
  apply grid_of_pure_numeric_transport102 hA M hM d Q N w Smax Qmax cls
  · intro; exact by dsimp [N]; omega
  · intro; exact le_rfl
  · intro j i; dsimp [M,Smax,cls,eQuotaAlt1858]; split <;> omega
  · intro j i; dsimp [Q,Qmax,eQuotaAlt1858]; split <;> omega
  · intro j; change (∑ i : Fin a, M i) = ∑ i, Q j i; rw [hM,hQ j]
  · intro j i
    rw [paper_sender_degree102 (by omega : 0<a) (by dsimp [N]; omega : 0<N j)]
    have hz : (a-1)/N j=0 := Nat.div_eq_of_lt (by dsimp [N]; omega)
    rw [hz,zero_add]
    have hh := h.minOwn
    dsimp [M,cls,eQuotaAlt1858,w]
    split <;> omega
  · intro j i
    have hh := h.minQ
    dsimp [Q,eQuotaAlt1858,w]
    split <;> omega
  · intro j; rw [hQ j]; exact h.hallOne
  · intro j; rw [hQ j]; exact h.hallTwo
  · intro g; have hh := h.ownerRoom; dsimp [M,eQuotaAlt1858]; split <;> omega
  · intro g; rw [hPrev]; exact h.axisRoom
  · intro g; rw [hPrev]; exact h.full
  · intro i; rw [hPair]
  · intro g j; rw [hPrev]; exact h.size
  · intro g
    rw [hPrev]
    simp only [Fintype.sum_unique]
    have h0 := h.receiver0
    have h1 := h.receiver1
    by_cases hg : g.val % 2=0
    · exact (by simpa only [w,Q,M,eQuotaAlt1858,hg,if_true] using h0)
    · exact (by simpa only [w,Q,M,eQuotaAlt1858,hg,if_false] using h1)
  · intro g
    rw [hM,Nat.sub_sub,hPrev]
    simp only [Fintype.sum_unique]
    have h0 := h.demand0
    have h1 := h.demand1
    by_cases hg : g.val % 2=0
    · exact (by simpa only [w,Q,M,eQuotaAlt1858,hg,if_true] using h0)
    · exact (by simpa only [w,Q,M,eQuotaAlt1858,hg,if_false] using h1)

#print axioms grid_of_even_pure_quota1858
end RectangularH3.EarlyTransport46
