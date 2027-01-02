import PlusPhysical
namespace RectangularH3.PlusPlane
open HalfPlane (swap_expected)
set_option maxHeartbeats 2700000
set_option maxRecDepth 40000
set_option Elab.async false
variable {s B m u a b c r:ℕ}

theorem before {n:ℕ} (pos:2<a+b) (h:n<expected a b c) :
    n*(a+b+c-2)<a*b*c := by
  unfold expected at h
  rw [Nat.ceilDiv_eq_add_pred_div] at h
  have j:=(Nat.le_div_iff_mul_le (by omega:0<a+b+c-2)).mp (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at j
  omega

def Two (a B c r:ℕ) :=
  ∃ s m, a=2*s ∧ r=s*m+1 ∧ MultiPlane.Range s B m ∧
     ((2*B-m)*c=m*(a+B-2)+1 ∨ (2*B-m)*c=m*(a+B-2)+2)

theorem squeeze (R:MultiPlane.Range s B m) (size:4*s≤2*s+B+c-2)
    (pos:0<u) (eq:expected (2*s) B c=s*m+u)
    (bd:(2*B-m)*c ≤ m*(2*s+B-2)+2*u) :
    u=1 ∧ ((2*B-m)*c=m*(2*s+B-2)+1 ∨ (2*B-m)*c=m*(2*s+B-2)+2) := by
  have hs:3≤s := (Nat.le_add_left _ _).trans R.2.2
  have hm:m≤2*B := by have:=R.2.1;omega
  let N:=2*s+B-2+c
  have hN:2*s+B+c-2=N := by unfold N;omega
  have w:=before (a:=2*s) (b:=B) (c:=c) (n:=s*m+(u-1)) (by omega) (by rw [eq];omega)
  rw [hN,Nat.add_mul,Nat.mul_assoc s m,show 2*s*B*c=s*(2*B*c) by ring] at w
  have g:m*N<2*B*c := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    omega
  have split:2*B*c=m*c+(2*B-m)*c := by
    rw [←Nat.add_mul,Nat.add_sub_of_le hm]
  have cost:m*N=m*(2*s+B-2)+m*c:=Nat.mul_add _ _ _
  have tu:u=1 := by
    by_contra! hu
    have e:2*u≤4*(u-1):=by omega
    have gap:2*B*c≤m*N+2*u:=by omega
    have bound:s*(2*u)≤(u-1)*N:=calc
      _≤s*(4*(u-1)):=Nat.mul_le_mul_left _ e
      _=(u-1)*(4*s):=by ring
      _≤(u-1)*N:=Nat.mul_le_mul_left _ (by omega)
    have extra:=Nat.mul_le_mul_left s gap
    rw [Nat.mul_add] at extra
    omega
  exact ⟨tu,by omega⟩

theorem axis_iff (h:2*a≤a+B+c-2) (ex:expected a B c=r) (nd:¬a∣2*r) :
    axis a B c r=true ↔ Two a B c r := by
  constructor
  · intro yes
    obtain ⟨s,m,u,rfl,rfl,rng,bd⟩:=unpack yes
    have u0:0<u := by
      by_contra! le
      have e:u=0:=by omega
      exact nd ⟨m,by rw [e,add_zero,Nat.mul_assoc]⟩
    obtain ⟨one,gap⟩:=squeeze rng (by omega) u0 ex bd
    exact ⟨s,m,rfl,by rw [one],rng,gap⟩
  rintro ⟨s,m,rfl,rfl,rng,bd⟩
  have hs:3≤s := (Nat.le_add_left _ _).trans rng.2.2
  have dv:(s*m+1)/s=m := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have md:(s*m+1)%s=1 := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  unfold axis
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by decide:0<2),dv,md]
  exact decide_eq_true ⟨rfl,rng.1,rng.2.1,rng.2.2,by omega⟩

theorem two_grid (p:Two a B c r) : GridSpan a B c r := by
  obtain ⟨s,m,rfl,rfl,R,h⟩:=p
  exact grid R (by omega)

theorem two_iff (h:a+b-2≤c) (ha:2≤a) (hb:2≤b) (ex:expected a b c=r)
    (nd:¬a∣2*r ∧ ¬b∣2*r) :
    check a b c=true ↔ Two a b c r ∨ Two b a c r := by
  rw [check,ex,Bool.or_eq_true_iff,axis_iff (by omega) ex nd.1,
      axis_iff (by omega) ((swap_expected (a:=b) (b:=a)).trans ex) nd.2]

#print axioms squeeze
#print axioms two_grid
#print axioms two_iff
end RectangularH3.PlusPlane
