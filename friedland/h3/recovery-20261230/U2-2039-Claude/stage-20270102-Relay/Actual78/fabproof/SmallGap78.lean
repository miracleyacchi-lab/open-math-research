import PlaneGap78
namespace RectangularH3.PlusPlane
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 46000
variable {a B s m c r:ℕ}

/-- The exact excess over the dimension for one fewer point. -/
def Small (a B c r:ℕ) :=
  ∃ s m, a=2*s ∧ r=s*m+1 ∧
    (a*B*c=(r-1)*(a+B+c-2)+s ∨ a*B*c=(r-1)*(a+B+c-2)+a)

theorem small_of_two (h:Two a B c r) : Small a B c r := by
  obtain ⟨s,m,rfl,rfl,⟨_,bound,ds⟩,p⟩:=h
  have a0:3≤s := (Nat.le_add_left _ _).trans ds
  have gap:2*B*c=m*c+(2*B-m)*c := by rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  refine ⟨s,m,rfl,rfl,?_⟩
  rw [show 2*s+B+c-2=2*s+B-2+c by omega,Nat.add_sub_cancel,show 2*s*B*c=s*(2*B*c) by ring]
  rcases p with p|p
  · left;rw [gap,p];ring
  right;rw [gap,p];ring

theorem range_short (hs:3≤s) (lo:3*B<2*s*B-(s*m+1))
    (lo':3*(2*s)<2*s*B-(s*m+1)) (bm:B<m) : MultiPlane.Range s B m := by
  let E:=2*s*B-s*m
  have ek:E=s*(2*B-m) := by
    unfold E
    rw [Nat.mul_sub,show 2*s*B=s*(2*B) by ring]
  have h1:3*B<E := by unfold E;omega
  have h2:3*(2*s)<E := by unfold E;omega
  have big:6<2*B-m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    rw [←ek]
    omega
  let K:=2*B-m-2
  have pos:0<K := by unfold K;omega
  have e:E=s*(K+2) := by rw [ek,show K+2=2*B-m by unfold K;omega]
  have small:3*(K+2)≤E := e.symm ▸ Nat.mul_le_mul_right _ hs
  have kk:E=(s-2)*K+2*K+s*2 := by
    rw [e,Nat.mul_add,Nat.sub_mul]
    have := Nat.mul_le_mul_right K (show 2≤s by omega)
    omega
  have gap:m-B<(s-2)*K := by
    have k:K=2*B-m-2:=rfl
    omega
  have divq:(m-B)/K<s-2:=(Nat.div_lt_iff_lt_mul pos).mpr gap
  exact ⟨bm,by omega,show (m-B)/K+3≤s by omega⟩

theorem two_of_small (ha:6≤a) (hb:3≤B) (hc:a+B-2+1≤c)
    (lo:3*B<a*B-r) (lo':3*a<a*B-r) (h:Small a B c r) : Two a B c r := by
  obtain ⟨s,m,rfl,rfl,h⟩:=h
  have hs:0<s:=by omega
  let L:=2*s+B-2
  rw [Nat.add_sub_cancel,show 2*s+B+c-2=L+c by unfold L;omega,
    show 2*s*B*c=s*(2*B*c) by ring] at h
  have g:2*B*c=m*(L+c)+1 ∨ 2*B*c=m*(L+c)+2 := by
    rcases h with h|h
    · exact .inl (Nat.eq_of_mul_eq_mul_left hs (h.trans (by ring)))
    exact .inr (Nat.eq_of_mul_eq_mul_left hs (h.trans (by ring)))
  have bm:B<m := by
    by_contra! v
    have e:=Nat.mul_le_mul_right (L+c) v
    rw [Nat.mul_add B] at e
    have w:=Nat.mul_le_mul_left B (show L+1≤c by exact hc)
    rw [Nat.mul_add,Nat.mul_one] at w
    rw [show 2*B*c=2*(B*c) by ring,Nat.mul_add m] at g
    rw [Nat.mul_add m] at e
    omega
  have R:=range_short (by omega:3≤s) lo lo' bm
  refine ⟨s,m,rfl,rfl,R,?_⟩
  rw [Nat.mul_add m] at g
  rw [Nat.sub_mul]
  unfold L at g
  omega

theorem small_grid (ha:6≤a) (hb:3≤B) (hc:a+B-2+1≤c)
    (lo:3*B<a*B-r) (lo':3*a<a*B-r) (h:Small a B c r) : GridSpan a B c r :=
  two_grid (two_of_small ha hb hc lo lo' h)

#print axioms small_of_two
#print axioms two_of_small
#print axioms small_grid
end RectangularH3.PlusPlane
