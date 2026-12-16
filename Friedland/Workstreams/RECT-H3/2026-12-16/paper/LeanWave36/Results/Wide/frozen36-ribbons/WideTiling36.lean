import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! A positive integer division into s+1 widths. Only q and s enter
the choice, not the size of the ambient tensor. -/
namespace RectangularH3.Wide29
variable {s q d n m t : ℕ}

theorem ribbon_tile (hs : 1≤s) (hq : s+2≤q) (hsq : s*s≤q) :
    ∃ n m t : ℕ, 1≤n ∧ m+t=s+1 ∧ m*n+t*(n+1)=q-1 ∧
      s*(n+1)≤q ∧ q≤s*n+2*n+2 := by
  let n := (q-1)/(s+1)
  let t := (q-1)%(s+1)
  let m := s+1-t
  have ht : t<s+1 := Nat.mod_lt _ (by omega)
  have hn : 1≤n := Nat.div_pos (by omega) (by omega)
  have hm : m+t=s+1 := Nat.sub_add_cancel ht.le
  have he : (s+1)*n+t=q-1 := Nat.div_add_mod _ _
  have hu : s≤n+1 := by
    have h : (s-1)*(s+1)≤q-1 := by
      have h' : (s-1)*(s+1)+1=s*s := by
        calc
          _ = (s-1+1)*(s-1+1) := by rw [show s+1=s-1+2 by omega];ring
          _ = _ := by rw [Nat.sub_add_cancel hs]
      omega
    have : s-1≤n := (Nat.le_div_iff_mul_le (by omega : 0<s+1)).mpr h
    omega
  have hj : m*n+t*(n+1)=(m+t)*n+t := by ring
  rw [hm,he] at hj
  rw [Nat.add_mul,Nat.one_mul] at he
  exact ⟨n,m,t,hn,hm,hj,by rw [Nat.mul_succ];omega,by omega⟩

theorem ribbon_room (hd : 2≤d) (hn : 1≤n) (h : q≤s*n+2*n+2) :
    q+d≤(d+1)*(d*n)+s*n := by
  have h₁ := Nat.mul_le_mul_right n hd
  have h₂ := Nat.mul_le_mul_left d h₁
  have h₃ : 2*d≤d*(2*n) := by
    rw [Nat.mul_comm 2 d]
    exact Nat.mul_le_mul_left d (by omega)
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem ribbon_tally (hs : 1≤s) (hq : s+2≤q)
    (hm : m+t=s+1) (ht : m*n+t*(n+1)=q-1) (h : s*(n+1)≤q) :
    m*(q-s*n)+t*(q-s*(n+1))=q+s := by
  have h₁ : q-s*n+s*n=q := Nat.sub_add_cancel (by rw [Nat.mul_succ] at h;omega)
  have h₂ : q-s*(n+1)+s*(n+1)=q := Nat.sub_add_cancel h
  apply Nat.add_right_cancel (m:=s*(m*n+t*(n+1)))
  calc
    _ = m*(q-s*n+s*n)+t*(q-s*(n+1)+s*(n+1)) := by ring
    _ = (m+t)*q := by rw [h₁,h₂,Nat.add_mul]
    _ = _ := by
      rw [hm,ht]
      calc
        _ = s*((q-1)+1)+q := by rw [Nat.sub_add_cancel (show 1≤q by omega)];ring
        _ = _ := by ring

#print axioms ribbon_tile
#print axioms ribbon_room
#print axioms ribbon_tally
end RectangularH3.Wide29
