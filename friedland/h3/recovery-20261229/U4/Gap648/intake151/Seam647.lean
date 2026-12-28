import Shared646
import Narrow645
namespace RectangularH3.Upper.Ridge
open Link Shared97 CrossRange Backwards107
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

theorem beforeEight (ha : 48≤a) (ab : a≤b) (lo : L a b<c)
    (big : 6*L a b<deficit a b c) (top : deficit a b c≤8*L a b) :
    2*L a b≤c ∧ expected a b c+deficit a b c=a*b ∧
      c*deficit a b c≤expected a b c*L a b := by
  have ll : L a b+2=a+b:=by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have z:=congrArg (fun i=>c*i) eq
  obtain ⟨s,t⟩:=rawVolume (by omega) ab lo.le
  refine ⟨?_,eq,by nlinarith only [z,s]⟩
  have mon:=Nat.zero_le ((a-48)*(b-48))
  have span : 49*L a b≤2*(a*b):=by
    zify [ha,show 48≤b by omega] at mon
    nlinarith only [mon,ll,ha,ab]
  by_contra! bad
  have u:=Nat.mul_le_mul bad.le top
  have w:=Nat.mul_le_mul_right (L a b) (show 33*L a b≤2*expected a b c by omega)
  have h:=Nat.mul_le_mul_right (L a b) (show 94≤L a b by omega)
  nlinarith only [t,z,u,w,h,bad,show 94≤L a b by omega]

def odd647 (a b c k : ℕ) : Prop :=
  let l:=L a b
  let y:=deficit a b c%l
  let m:=expected a b c-c*k
  l≤y+k*(k+1) ∧ ¬covered c l k m y ∧ (l%2=1 ∨ y%2=1)

def split647 (a b c k : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  let l:=L a b
  let e:=deficit a b c
  2*l≤c ∧ e/l=k ∧ 0<e%l ∧ e=k*l+e%l ∧
    ((∃m, test a b c (expected a b c) l e (e%l) m) ∨ odd647 a b c k)

theorem cut6 {P : Scope} (z : outside P a b c) (ha : 48≤a) (ab : a≤b) (hb : b≤78)
    (lo : L a b<c) (big : 6*L a b<deficit a b c) (stop : deficit a b c≤7*L a b) :
    split647 a b c 6 hyp6 := by
  obtain ⟨long,total,vol0⟩:=beforeEight ha ab lo (by omega) (by omega)
  let l:=L a b
  let e:=deficit a b c
  let y:=e%l
  have ll : l+2=a+b:=by unfold l L;omega
  have pos : 0<l:=by omega
  have late : 3*L a b≤2*c:=by omega
  have outside0:=z
  have r:=remaining outside0 ha ab late
  have py : 0<y:=r.1
  have cap : y<l:=Nat.mod_lt e pos
  have bot : 6*l<e:=big
  have top : e≤7*l:=stop
  have rem : l*(e/l)+y=e:=Nat.div_add_mod e l
  have eq : e/l=6:=by
    have h : 6≤e/l:=(Nat.le_div_iff_mul_le pos).2 bot.le
    by_contra! ne
    have u:=Nat.mul_le_mul_left l (show 7≤e/l by omega)
    omega
  rw [eq] at rem
  have bal : e=6*l+y:=by omega
  refine ⟨long,eq,py,bal,?_⟩
  by_cases good : y+42<l
  · exact .inl (numeric6 ha ab hb ll long total vol0 bal py good)
  right
  have high : l≤y+6*(6+1):=by omega
  have tier : y+6*(6-1)+3≤(a-2*6-1)*((b-6-1)/(6+1)):=by
    have h:=Nat.mul_le_mul_right ((b-6-1)/(6+1)) (show 35≤a-2*6-1 by omega)
    omega
  have ex : ¬covered c l 6 (expected a b c-c*6) y:=by
    intro covered0
    apply outside0.2.1
    refine ⟨late,.inr (.inr ?_)⟩
    change 4≤e/l ∧ l≤y+e/l*(e/l+1) ∧
      y+e/l*(e/l-1)+3≤(a-2*(e/l)-1)*((b-e/l-1)/(e/l+1)) ∧
      covered c l (e/l) (expected a b c-c*(e/l)) y
    rw [eq]
    exact ⟨by decide,high,tier,covered0⟩
  refine ⟨high,ex,?_⟩
  change l%2=1 ∨ y%2=1
  by_contra! even
  have le : l%2=0:=by omega
  have ye : y%2=0:=by omega
  obtain ⟨_,_,vol,_⟩:=balances (k:=6) ha ab ll late (show e=l*6+y by omega) (by decide)
  apply ex
  unfold covered
  have f : (y+6*(6-1)+2*6-l)%2=0:=by
    have hd:= Nat.sub_add_cancel high
    have u:=Nat.mod_add_div l 2
    have v:=Nat.mod_add_div y 2
    omega
  have g : (y+6*(6-1))%2=0:=by omega
  simpa only [f,g,Nat.mul_zero,Nat.add_zero] using vol

theorem cut7 {P : Scope} (z : outside P a b c) (ha : 48≤a) (ab : a≤b) (hb : b≤119)
    (lo : L a b<c) (big : 7*L a b<deficit a b c) (stop : deficit a b c≤8*L a b) :
    split647 a b c 7 hyp7 := by
  obtain ⟨long,total,vol0⟩:=beforeEight ha ab lo (by omega) (by omega)
  let l:=L a b
  let e:=deficit a b c
  let y:=e%l
  have ll : l+2=a+b:=by unfold l L;omega
  have pos : 0<l:=by omega
  have late : 3*L a b≤2*c:=by omega
  have outside0:=z
  have r:=remaining outside0 ha ab late
  have py : 0<y:=r.1
  have cap : y<l:=Nat.mod_lt e pos
  have bot : 7*l<e:=big
  have top : e≤8*l:=stop
  have rem : l*(e/l)+y=e:=Nat.div_add_mod e l
  have eq : e/l=7:=by
    have h : 7≤e/l:=(Nat.le_div_iff_mul_le pos).2 bot.le
    by_contra! ne
    have u:=Nat.mul_le_mul_left l (show 8≤e/l by omega)
    omega
  rw [eq] at rem
  have bal : e=7*l+y:=by omega
  refine ⟨long,eq,py,bal,?_⟩
  by_cases good : y+56<l
  · exact .inl (numeric7 ha ab hb ll long total vol0 bal py good)
  right
  have high : l≤y+7*(7+1):=by omega
  have tier : y+7*(7-1)+3≤(a-2*7-1)*((b-7-1)/(7+1)):=by
    have h:=Nat.mul_le_mul_right ((b-7-1)/(7+1)) (show 33≤a-2*7-1 by omega)
    omega
  have ex : ¬covered c l 7 (expected a b c-c*7) y:=by
    intro covered0
    apply outside0.2.1
    refine ⟨late,.inr (.inr ?_)⟩
    change 4≤e/l ∧ l≤y+e/l*(e/l+1) ∧
      y+e/l*(e/l-1)+3≤(a-2*(e/l)-1)*((b-e/l-1)/(e/l+1)) ∧
      covered c l (e/l) (expected a b c-c*(e/l)) y
    rw [eq]
    exact ⟨by decide,high,tier,covered0⟩
  refine ⟨high,ex,?_⟩
  change l%2=1 ∨ y%2=1
  by_contra! even
  have le : l%2=0:=by omega
  have ye : y%2=0:=by omega
  obtain ⟨_,_,vol,_⟩:=balances (k:=7) ha ab ll late (show e=l*7+y by omega) (by decide)
  apply ex
  unfold covered
  have f : (y+7*(7-1)+2*7-l)%2=0:=by
    have hd:= Nat.sub_add_cancel high
    have u:=Nat.mod_add_div l 2
    have v:=Nat.mod_add_div y 2
    omega
  have g : (y+7*(7-1))%2=0:=by omega
  simpa only [f,g,Nat.mul_zero,Nat.add_zero] using vol

theorem seam647 {P : Scope} (z : still P a b c) (ha : 48≤a) (ab : a≤b) (lo : L a b<c) :
    split647 a b c 6 hyp6 ∨ split647 a b c 7 hyp7 ∨ 8*L a b<deficit a b c := by
  have hi:=z.1.1.1
  have x:=hi.1.1.1.1.1.1.1
  rcases z.2.2 with h|h|h
  · exact .inl (cut6 x ha ab h.2.1 lo hi.2 h.1)
  · exact .inr (.inl (cut7 x ha ab h.2.2.1 lo h.1 h.2.1))
  exact .inr (.inr h)
#print axioms seam647
end RectangularH3.Upper.Ridge
