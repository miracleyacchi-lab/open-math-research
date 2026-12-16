import MidSpareGeometry
import UniformChoice
import MatchingCovers

/-!
A cyclic star may leave labels outside the marked owner lists. In that case
the sufficient local count is the full receiver budget, not a divisibility
condition on r. This is a constructive statement about tangent rows.
-/
namespace RectangularH3.Packet.Multi.Spare

theorem room {a b c m k d e n r : ℕ} (ha : d+2≤a) (hr : a*m≤r)
    (hb : b=m+k) (hc : c=m+d*m+e) (hk : 0<k) (hn : 0<n)
    (hd : 1≤d) (hfull : d*(k-1)+n=m) (hbudget : b*c≤r+m*L b c) :
    k+(n-1)≤m ∧ m+d*m+m+(k*e-min (n*m) (k*e))≤r := by
  have hcap : k+(n-1)≤m := by
    have := Nat.mul_le_mul_right (k-1) hd
    omega
  have hl : m+d*m+m≤r := by
    have h := Nat.mul_le_mul_right m ha
    rw [Nat.add_mul] at h
    omega
  have hu : k*e + m+d*m+m ≤ n*m+r := by
    have h₁ : d*k+n=m+d := by
      have hx : d*(k-1)+d=d*k := by rw [← Nat.mul_succ,show (k-1).succ=k by omega]
      omega
    have h₂ : L b c+2=b+c := by unfold L; omega
    linarith only [hbudget,congrArg (fun t => k*t) hc,congrArg (fun t => t*c) hb,
      congrArg (fun t => t*m) h₁,congrArg (fun t => t*m) h₂,
      congrArg (fun t => t*m) hb]
  exact ⟨hcap,by omega⟩

/-- The right endpoint c=a*m is allowed: in the selected profile,
e>0 forces d+1<a even at equality. -/
theorem grid_large {a b c m r : ℕ} (hr : a*m≤r)
    (hm : 0<m) (hmb : m<b) (hb : b≤2*m) (hc : 2*m<c) (hca : c≤a*m)
    (hbudget : b*c≤r+m*L b c) : GridSpan a b c r := by
  have hca' : c<(a+1)*m := by rw [Nat.add_mul,Nat.one_mul]; omega
  obtain ⟨k,d,e,n,hb',hc',_,hd,hk,he,hn,hfull,hs⟩ :=
    Multi.choose ⟨hm,hmb,hb,hc,hca'⟩
  have ha : d+2≤a := by
    by_contra! h
    have h' := Nat.mul_le_mul_right m (show a≤d+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at h'
    omega
  obtain ⟨hcap,hroom⟩ := room ha hr hb' hc' hk hn hd hfull hbudget
  exact uniform ha hr hb' hc' hm hk he hn hcap hfull.le hs hroom

/-- Match when there are few marks, otherwise use the augmented cyclic
star with spare ordinary labels. -/
theorem grid_budget {a b c m r : ℕ} (ha : 2≤a) (hbc : 2≤b+c)
    (hr : a*m≤r) (hmb : m<b) (hc : 2*m<c) (hca : c≤a*m)
    (hbudget : b*c≤r+m*L b c) : GridSpan a b c r := by
  by_cases h : 2*m≤b
  · apply Boundary.Matching.swap_first
    apply Boundary.Matching.swap_last
    exact Boundary.Matching.grid_of_matching_budget h hc.le ha hbc hr hbudget
  exact grid_large hr (by omega) hmb (by omega) hc hca hbudget

#print axioms grid_large
#print axioms grid_budget
end RectangularH3.Packet.Multi.Spare
