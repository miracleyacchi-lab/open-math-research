import Mathlib.Tactic.Linarith

/-!
# The exact augmented-stack budget

The single ordinary channel per destination accounts for d rather than
d*k in the free-column calculation. No division or truncation of a
signed inequality is needed.
-/
namespace RectangularH3.Packet.Multi

theorem room {a b c m k d e n r : ℕ} (ha : d+2≤a) (hr : r=a*m)
    (hb : b=m+k) (hc : c=m+d*m+e) (hk : 0<k) (hn : 0<n)
    (hd : 1≤d) (hfull : d*(k-1)+n=m) (hbudget : k*c≤m*(a+b-2)) :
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
    have h₂ : a+b-2+2=a+b := by omega
    linarith only [hr,hbudget,congrArg (fun t => k*t) hc,
      congrArg (fun t => t*m) h₁,congrArg (fun t => t*m) h₂,
      congrArg (fun t => t*m) hb]
  exact ⟨hcap,by omega⟩

#print axioms room
end RectangularH3.Packet.Multi
