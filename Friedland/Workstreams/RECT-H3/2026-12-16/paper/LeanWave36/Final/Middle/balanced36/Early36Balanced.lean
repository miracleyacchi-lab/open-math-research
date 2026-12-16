import Early36Scaled
import WideSymmetricFinal36

/-! A full ribbon of slope j+t j/q for any j≥2. The branch n+1
is used v times, the other branch t+1-v times. Both widths and
the first height are allowed to grow. -/
namespace RectangularH3.Middle36
open Split26 Wide29
variable {a b c j t d n q v k : ℕ}

theorem room (hj : 2≤j) (hd : d=2*j-2) (hn : t+2≤n) (hv : v≤t) :
    d + (j*(n+v)+1) ≤ n*(j*d) := by
  have hu := Nat.mul_le_mul_left j (show v+2≤n by omega)
  rw [Nat.mul_add,Nat.mul_comm j 2] at hu
  have hg := Nat.mul_le_mul_left (j*n) (show 2≤d by omega)
  rw [Nat.mul_comm (j*n) 2] at hg
  rw [Nat.mul_add,show n*(j*d)=j*n*d by ring]
  omega

theorem balanced_seed (hj : 2≤j) (hd : d=2*j-2) (hn : t+2≤n) (hv : v≤t)
    (hq : q=j*((t+1)*n+v)+1) :
    ∃ y : ℕ, (q*(2*j)-(j*q+j*t))*(d*(q-1)) =
      (j*q+j*t)*(2*j-2)+q*(j*q+j*t+y) ∧
      NatRealized (2*j) q (d*(q-1)) (j*q+j*t) 0 y 0 := by
  let l := j*(n+v)+1
  let s := j*t
  let m := t+1-v
  have hm : m+v=t+1 := by unfold m;omega
  have hl : l+s*n=q := by unfold l s;rw [hq];ring
  have hu : s+2*j≤l := by
    have h := Nat.mul_le_mul_left j (show t+2≤n+v by omega)
    rw [Nat.mul_add,Nat.mul_comm j 2] at h
    unfold s l;omega
  have hw := room hj hd hn hv
  change d+l≤n*(j*d) at hw
  have hw' : n*(j*d)≤(n+1)*(j*d) := Nat.mul_le_mul_right _ (by omega)
  have hl' : l-s+s*(n+1)=q := by rw [Nat.mul_succ];omega
  have u := part hj hd (by omega : 0<n) hl (by omega) rfl (by omega) hw
  have w := part hj hd (by omega : 0<n+1) hl' (by omega) rfl
    (by omega) (by omega)
  have e : m*(j*l)+v*(j*(l-s))=j*q+s := by
    apply Nat.add_right_cancel (m:=v*(j*s))
    calc
      _ = m*(j*l)+v*(j*(l-s+s)) := by ring
      _ = (m+v)*(j*l) := by rw [Nat.sub_add_cancel (by omega : s≤l)];ring
      _ = _ := by rw [hm,hq];unfold l s;ring
  have f : m*(n*(j*d))+v*((n+1)*(j*d))=d*(q-1) := by
    rw [hq,Nat.add_sub_cancel,←hm]
    ring
  have g := (u.times m (by omega)).add (w.times v (by omega)) e.le
  rw [e,f] at g
  exact ⟨_,g.finish⟩

theorem balanced_rate (H : Strict a b c) (hj : 2≤j) (hn : t+2≤n) (hv : v≤t)
    (hq : q=j*((t+1)*n+v)+1) (ha : q≤a) (hk : a=2*j+q*k)
    (hw : (2*j-2)*(q-1)≤b) (hc : q∣c)
    (hr : q*expected a b c=(j*q+j*t)*c) :
    GridSpan a b c (expected a b c) := by
  let d := 2*j-2
  have h₀ : 2*j≤q-1 := by
    have hu : 2≤(t+1)*n+v := by rw [Nat.add_mul,Nat.one_mul];omega
    have := Nat.mul_le_mul_left j hu
    rw [Nat.mul_comm j 2] at this
    omega
  have h₁ : q≤j*q := Nat.le_mul_of_pos_left q (by omega)
  have h₂ : j*t≤q := by
    have hu : t≤(t+1)*n+v := by
      have := Nat.le_mul_of_pos_right (t+1) (show 0<n by omega);omega
    exact (Nat.mul_le_mul_left j hu).trans (by omega)
  have h₃ : q+(j*q+j*t)≤q*(2*j) := by
    have := Nat.mul_le_mul_right q hj
    rw [show q*(2*j)=2*(j*q) by ring];omega
  have h₄ : q≤d*(q-1) := by
    have h := Nat.mul_le_mul_right (q-1) (show 2≤d by unfold d;omega)
    omega
  have h₅ : q*(2*j)≤d*(q-1)*q := by
    rw [Nat.mul_comm q (2*j)]
    exact Nat.mul_le_mul_right q (by omega)
  exact lifted_transposed H (by omega) ha (by omega) h₃ hw h₄
    (h₃.trans h₅) (by omega) hk (balanced_seed hj rfl hn hv hq) hc hr

#print axioms room
#print axioms balanced_seed
#print axioms balanced_rate
end RectangularH3.Middle36
