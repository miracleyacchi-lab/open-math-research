import Quadratic632
namespace RectangularH3.Upper.Paper89
open V24U2
set_option Elab.async false
set_option maxHeartbeats 19100000
set_option maxRecDepth 118000
variable {a b l E e r w c p : ℕ}

theorem wide633 (hl : 94≤l) (bottom : 5*l≤e) (top : 4*e≤23*l) (money : 18*l≤r)
    (long : 3*l≤c) (price : c*e≤r*l) (cut : w<l) :
    bounded e c r w (8*(l-w)) (max w ((1+r*w-w*(e+l-w)+(c-l-1))/(c-l)))
      (min e (w*(e+l-w)/l)) := by
  have pay : e*e+4*l*l≤8*l*(e-l):=by
    have t:=Nat.mul_le_mul (Nat.zero_le (e-5*l)) (Nat.zero_le (23*l-4*e))
    have q:=Nat.mul_le_mul_right l top
    zify [top,bottom,show l≤e by omega] at t q ⊢
    nlinarith only [t,q]
  apply boundFrom (by omega) (le_max_left _ _) (min_le_left _ _)
  intro p low high
  have wp:= (le_max_left _ _).trans low
  have full:= (le_max_right _ _).trans low
  refine withSlack (z:=4) (u:=4) (k:=8) (by omega) (by omega) pay price cut wp high
    (by have := Nat.mul_pos (show 0<l by omega) (show 0<l by omega);nlinarith only [this,pay]) ?_ ?_
  · intro t
    have up : 4*p≤23*w := by
      apply Nat.le_of_mul_le_mul_left (c:=l) _ (by omega)
      nlinarith only [t,Nat.mul_le_mul_right w top]
    have a:=Nat.mul_le_mul up top
    have b:=Nat.mul_le_mul_right l money
    have d:=Nat.mul_le_mul_right l cut.le
    zify [cut.le] at a b d ⊢
    nlinarith only [a,b,d,Nat.zero_le (l*l)]
  intro t
  have hp:=bigClip (u:=2) (by omega) (by omega) (by omega) price cut full t
  have ge : 2*w≤p:=by
    apply Nat.le_of_mul_le_mul_left (c:=l) _ (by omega)
    have big:=Nat.mul_le_mul_right w bottom
    zify [t,cut.le] at hp ⊢
    nlinarith only [big,hp,Nat.zero_le (w*w),Nat.zero_le (w*l)]
  have s:=Nat.mul_le_mul_right (l-w) ge
  rw [Nat.mul_assoc] at s
  omega



theorem thin633 (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (bottom : 5*l≤e) (top : 4*e≤23*l) (long : 16*l≤5*c)
    (price : c*e≤r*l) (cut : w<l) (small : w<7+(a-1)) :
    twoTests e c r w (8*(l-w-(7-cycleCount 7 a w))) := by
  apply (exactTwo (by omega) (show w≤e by omega)).2
  intro p wp pe
  refine Move.quadratic (by omega) bottom top long (by omega) price wp pe ?_
  by_cases g : 10≤w
  · have h:=countHigh (a:=a) (k:=7) g
    by_cases j : w≤a+1
    · omega
    have more : 3≤cycleCount 7 a w:=by
      unfold cycleCount count30
      dsimp only
      split <;> omega
    omega
  omega
theorem rich633 (ha : 48≤a) (hb : 48≤b) (ab : a≤b) (lo : L a b<c)
    (bottom : 5*L a b≤deficit a b c) (top : 4*deficit a b c≤23*L a b) :
    18*L a b≤expected a b c ∧ 16*L a b≤5*c ∧ c*deficit a b c≤expected a b c*L a b := by
  have ll : L a b+2=a+b:=by unfold L;omega
  have eq : expected a b c + deficit a b c=a*b:=by unfold deficit at *;omega
  have span : 49*L a b≤2*(a*b):=by
    have v:=Nat.zero_le ((a-48)*(b-48))
    zify [ha,hb] at v ⊢
    nlinarith only [v,ll,ha,hb]
  have rich : 75*L a b≤4*expected a b c:=by omega
  have z:=congrArg (fun n=>c*n) eq
  have ⟨s,t⟩:=CrossRange.rawVolume (by omega) ab lo.le
  refine ⟨by omega,?_,by nlinarith only [s,z]⟩
  by_contra! f
  have p:=Nat.mul_le_mul_right (L a b) rich
  have v:=Nat.mul_le_mul f.le top
  have h:=Nat.mul_le_mul_left (L a b) (show 94≤L a b by omega)
  nlinarith only [p,v,z,h,f,t,bottom]
theorem test633 (ha : 48≤a) (ab : a≤b) (hb : 48≤b) (lo : L a b<c)
    (bottom : 5*L a b≤deficit a b c) (top : 4*deficit a b c≤23*L a b) :
    cycleTest a b c (expected a b c) 8 := by
  have ll : L a b+2=a+b:=by unfold L;omega
  obtain ⟨money,long,price⟩:=rich633 ha hb ab lo bottom top
  have high : deficit a b c ≤ 8*(L a b-8+1):=by omega
  have plenty : deficit a b c+(8+1)≤expected a b c:=by omega
  refine ⟨by decide,by decide,by omega,by omega,lo,(show L a b≤deficit a b c by omega),plenty,high,?_⟩
  intro i
  dsimp only
  split
  next big =>
    unfold cut
    rw [if_pos big]
    exact wide633 (by omega) bottom top money (by omega) price i.isLt
  next small =>
    exact thin633 ha ab ll bottom top long price i.isLt (by omega)
#print axioms test633


end RectangularH3.Upper.Paper89
