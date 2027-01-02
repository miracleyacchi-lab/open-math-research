import SmallGap78
import PlusLiteral
namespace RectangularH3.U2Jan.Box78
open Backwards107 Backwards107.YearEnd Reduction980 HalfBox PlusPlane
open DotFiniteNarrow2039
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 25000
variable {a b c r:ℕ}

def byAxis (x y c r:ℕ):Bool :=
  let s:=x/2
  let m:=r/s
  decide (x=2*s ∧ r=s*m+1 ∧
    (x*y*c=(r-1)*(x+y+c-2)+s ∨ x*y*c=(r-1)*(x+y+c-2)+x))

theorem axis_small (ha:6≤a) : byAxis a b c r=true ↔ Small a b c r := by
  unfold byAxis
  dsimp only
  constructor
  · intro h
    exact ⟨_,_,of_decide_eq_true h⟩
  rintro ⟨s,m,e,f,g⟩
  have h:a/2=s:=by omega
  have k:r/s=m := by
    rw [f,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  rw [h,k]
  exact decide_eq_true ⟨e,f,g⟩

def test (a b c r:ℕ):Bool :=
  let L0:=a+b-2
  decide (25≤a ∧ a≤47 ∧ 4*a≤b ∧ b<400*a ∧ b≤18799 ∧ r≤827155 ∧
    0<r ∧ r<a*b ∧ 3*b<a*b-r ∧ L0+5≤c ∧
    c=min ((a-1)*(b-1)-1) (r*L0/(a*b-r)) ∧
    max (b+1) ((r-1)*L0/(a*b-r+1)+1)≤c ∧ 2*r%a≠0 ∧ 2*r%b≠0) &&
    (byAxis a b c r || byAxis b a c r)

def row (a b c r:ℕ) := 25≤a ∧ 4*a≤b ∧ literalFiniteWindow0031 a b r ∧
    c=smallRankHigh0225 a b r ∧ ¬Half a b r ∧ PlusPlane.check a b c=true

theorem both_axes (ha:6≤a) (hb:6≤b) (hc:a+b-2+1≤c)
    (lo:3*b<a*b-r) (lo':3*a<a*b-r) (ex:expected a b c=r) (nd:¬Half a b r) :
    (byAxis a b c r || byAxis b a c r)=true ↔ PlusPlane.check a b c=true := by
  have ff:¬a∣2*r ∧ ¬b∣2*r := ⟨fun e=>nd (.inl e),fun e=>nd (.inr e)⟩
  rw [Bool.or_eq_true_iff,axis_small ha,axis_small hb,two_iff (by omega) (by omega) (by omega) ex ff]
  constructor
  · rintro (s|s)
    · exact Or.inl (two_of_small ha (by omega) hc lo lo' s)
    exact Or.inr (two_of_small hb (by omega) (by omega) (by rwa [Nat.mul_comm b]) (by rwa [Nat.mul_comm b]) s)
  exact fun u=>u.imp small_of_two small_of_two

theorem exact_test : test a b c r=true ↔ row a b c r := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha,up,ab,u,v,w,p,q,d,l,t,s,n,m⟩,ax⟩
    have eq:c=smallRankHigh0225 a b r := t
    have r0:literalFiniteWindow0031 a b r := by
      refine ⟨by omega,by omega,p,q,?_,Or.inr (Or.inr ⟨ha,up,ab,u,v,w⟩),?_,d⟩ <;>
        rw [←eq]
      · exact s
      exact l
    have nd:¬Half a b r := fun h=>h.elim (fun e=>n (Nat.mod_eq_zero_of_dvd e)) (fun e=>m (Nat.mod_eq_zero_of_dvd e))
    have ex:expected a b c=r:=by rw [eq,HalfBox.top r0]
    exact ⟨ha,ab,r0,eq,nd,(both_axes (by omega) (by omega) (by omega) d (by omega) ex nd).mp ax⟩
  rintro ⟨ha,ab,g,eq,nd,c0⟩
  have ex:expected a b c=r:=by rw [eq,HalfBox.top g]
  obtain ⟨_,_,p,q,s,t,l,d⟩:=g
  rw [←eq] at s l
  unfold L at l
  have na:2*r%a≠0:=fun e=>nd (.inl (Nat.dvd_of_mod_eq_zero e))
  have nb:2*r%b≠0:=fun e=>nd (.inr (Nat.dvd_of_mod_eq_zero e))
  rcases t with h|h|⟨_,up,_,u,v,w⟩
  · omega
  · omega
  exact ⟨⟨ha,up,ab,u,v,w,p,q,d,l,eq,s,na,nb⟩,
     (both_axes (by omega) (by omega) (by omega) d (by omega) ex nd).mpr c0⟩

theorem certified_grid (hit:test a b c r=true) :
    row a b c r ∧ expected a b c=r ∧ GridSpan a b c r := by
  have e:=exact_test.mp hit
  obtain ⟨_,_,w,rfl,_,p⟩:=e
  exact ⟨exact_test.mp hit,HalfBox.top w,PlusBoxes.yes w p⟩

#print axioms both_axes
#print axioms exact_test
#print axioms certified_grid
end RectangularH3.U2Jan.Box78
