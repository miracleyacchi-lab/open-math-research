import HalfPlaneArithmetic
namespace RectangularH3.MultiPlane
open scoped BigOperators
open HalfPlane (Height bounds dimension swap_expected)
set_option maxHeartbeats 6000000
set_option Elab.async false
def Range (s B m : ℕ) :=
  let K := 2*B-m-2
  B<m ∧ m+2<2*B ∧ (m-B)/K+3≤s

theorem top {s B m c : ℕ} (r : Range s B m)
    (hc : (2*B-m)*c ≤ m*(2*s+B-2)) :
    ∃ q R K l : ℕ, 3≤s ∧ q+2≤s ∧ R<K ∧ K+2<B ∧ 0<l ∧
      B=K+2+R+q*K ∧ m=K+2+2*(R+q*K) ∧ c≤m+q*m+l ∧
      (R+2)*m<(K+2)*l ∧ l+(K+1)/2≤m+(s-q-2)*m ∧
      (K+2)*l≤(R+2)*m+2*((s-q-2)*m) := by
  let K:=2*B-m-2
  let D:=m-B
  let q:=D/K
  let R:=D%K
  let n:=s-q-2
  let l:=Height K R m n
  obtain ⟨bm,m2,dist⟩ := r
  change q+3≤s at dist
  have hk : 0<K := by unfold K;omega
  have rk : R<K := Nat.mod_lt _ hk
  have dd : R+q*K=D := by rw [Nat.mul_comm q];exact Nat.mod_add_div D K
  have eq : K+2=2*B-m := by unfold K;omega
  have b : B=K+2+R+q*K := by unfold D at dd;omega
  have m0 : m=K+2+2*(R+q*K) := by unfold D at dd;omega
  have nn : 1≤n := by unfold n;omega
  obtain ⟨lp,gap,line,u⟩ := bounds (m:=m) rk (by omega) nn
  refine ⟨q,R,K,l,(Nat.le_add_left 3 q).trans dist,by omega,rk,by omega,lp,b,m0,?_,gap,line,u⟩
  rw [←eq] at hc
  have key : 2*s+B-2=(K+2)+q*(K+2)+(R+2)+2*n := by
    unfold n;rw [Nat.mul_add q K 2];omega
  have budget : m*(2*s+B-2) = (K+2)*(m+q*m)+((R+2)*m+2*(n*m)) := by rw [key];ring
  have lo : (K+2)*(c-(m+q*m)) ≤ (R+2)*m+2*(n*m) := by
    rw [Nat.mul_sub];omega
  rw [Nat.mul_comm] at lo
  have e : c-(m+q*m)≤l := (Nat.le_div_iff_mul_le (by omega : 0<K+2)).mpr lo
  omega

theorem budget {s B m c : ℕ} (r : Range s B m)
    (e : expected (2*s) B c=s*m) : (2*B-m)*c≤m*(2*s+B-2) := by
  obtain ⟨_,h2,hs⟩:=r
  have hp : 3≤s := (Nat.le_add_left 3 _).trans hs
  have h := dimension (b:=B) (a:=2*s) (c:=c) (by omega)
  rw [e,show 2*s+B+c-2=2*s+B-2+c by omega] at h
  have h' : 2*B*c ≤ m*(2*s+B-2+c) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<s by omega)
    rw [show s*(2*B*c)=2*s*B*c by ring,←Nat.mul_assoc]
    exact h
  rw [Nat.mul_add] at h'
  rw [Nat.sub_mul]
  omega

def axis (a B r : ℕ) : Bool :=
  let s:=a/2
  let m:=r/s
  let K:=2*B-m-2
  decide (a=2*s ∧ r=s*m ∧ B<m ∧ m+2<2*B ∧ (m-B)/K+3≤s)

def check (a b c : ℕ) : Bool :=
  axis a b (expected a b c) || axis b a (expected a b c)

theorem unpack {a B r : ℕ} (h : axis a B r=true) :
    ∃ s m, a=2*s ∧ r=s*m ∧ Range s B m := by
  unfold axis at h
  dsimp only at h
  have x:=of_decide_eq_true h
  exact ⟨a/2,r/(a/2),x⟩

theorem swap_expected {a b c : ℕ} : expected a b c=expected b a c := by
  unfold expected
  rw [Nat.add_comm a,Nat.mul_comm a]

theorem central_hit : check 8 20000 33343=true := by decide +kernel
#print axioms top
#print axioms budget
#print axioms unpack
end RectangularH3.MultiPlane
