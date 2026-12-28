import Quad636
namespace RectangularH3.Upper.Paper89
open V24U2
set_option Elab.async false
set_option maxHeartbeats 19100000
set_option maxRecDepth 118000
variable {a b l E e r w c p : ℕ}

theorem wide637 (hl : 94≤l) (bottom : 6*l≤e) (top : e≤7*l) (money : 23*l≤r)
    (long : 3*l≤c) (price : c*e≤r*l) (cut : w<l) :
    bounded e c r w (9*(l-w)) (max w ((1+r*w-w*(e+l-w)+(c-l-1))/(c-l)))
      (min e (w*(e+l-w)/l)) := by
  have pay : e*e+5*l*l≤9*l*(e-l):=by
    have t:=Nat.mul_le_mul (Nat.zero_le (e-6*l)) (Nat.zero_le (7*l-e))
    have q:=Nat.mul_le_mul_right l top
    zify [top,bottom,show l≤e by omega] at t q ⊢
    nlinarith only [t,q]
  apply boundFrom (by omega) (le_max_left _ _) (min_le_left _ _)
  intro p low high
  have wp:= (le_max_left _ _).trans low
  have full:= (le_max_right _ _).trans low
  refine withSlack (z:=5) (u:=6) (k:=9) (by omega) (by omega) pay price cut wp high
    (by have := Nat.mul_pos (show 0<l by omega) (show 0<l by omega);nlinarith only [this,pay]) ?_ ?_
  · intro t
    have up : p≤7*w := by
      apply Nat.le_of_mul_le_mul_left (c:=l) _ (by omega)
      nlinarith only [t,Nat.mul_le_mul_right w top]
    have a:=Nat.mul_le_mul up top
    have b:=Nat.mul_le_mul_right l money
    have d:=Nat.mul_le_mul_right l cut.le
    zify [cut.le] at a b d ⊢
    nlinarith only [a,b,d,Nat.zero_le (l*l)]
  intro t
  have hp:=bigClip (u:=2) (by omega) (by omega) (by omega) price cut full t
  have ge : 3*w≤p:=by
    apply Nat.le_of_mul_le_mul_left (c:=l) _ (by omega)
    have big:=Nat.mul_le_mul_right w bottom
    zify [t,cut.le] at hp ⊢
    nlinarith only [big,hp,Nat.zero_le (w*w),Nat.zero_le (w*l)]
  have s:=Nat.mul_le_mul_right (l-w) ge
  rw [Nat.mul_assoc] at s
  omega



theorem cash637 (ha : 48≤a) (ab : a≤b) (hb : 79≤b) (lo : L a b<c)
    (bot : 6*L a b≤deficit a b c)
    (top : deficit a b c≤7*L a b) :
    let l:=L a b
    23*l≤expected a b c ∧ 16*l≤5*c ∧ 75*(a+6)+33*l≤20*c ∧
    115*(a+6)+13*l≤20*c ∧ c*deficit a b c≤expected a b c*l := by
  intro l
  have ll : l+2=a+b:=by unfold l L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have v:=Nat.zero_le ((a-48)*(b-79))
  have span : 79*a+48*b≤a*b+48*79:=by
    zify [ha,hb] at v ⊢
    nlinarith only [v]
  have cap : deficit a b c≤7*l:=top
  have z:=congrArg (fun n=>c*n) eq
  obtain ⟨s,t⟩:=CrossRange.rawVolume (by omega) ab lo.le
  change c*a*b≤expected a b c*(c+l) at s
  change expected a b c*(c+l)<c*a*b+(c+l) at t
  have price : c*deficit a b c≤expected a b c*l:=by nlinarith only [s,z]
  by_cases small : c≤5*l
  · have pay : expected a b c < 7*c+6:=by
      apply Nat.lt_of_mul_lt_mul_right (a:=l)
      nlinarith only [z,t,Nat.mul_le_mul_left c cap,small]
    exact ⟨by omega,by omega,by omega,by omega,price⟩
  exact ⟨by omega,by omega,by omega,by omega,price⟩

theorem test637 (ha : 48≤a) (ab : a≤b) (hb : 79≤b) (lo : L a b<c)
    (bot : 6*L a b≤deficit a b c) (top : deficit a b c≤7*L a b) :
    cycleTest49 a b c (expected a b c) 9 ∧ (110≤b → Test a b c (expected a b c) 9) := by
  have ll : L a b+2=a+b:=by unfold L;omega
  obtain ⟨money,long,f,g,price⟩:=cash637 ha ab hb lo bot top
  have high : deficit a b c ≤ 9*(L a b-9+1):=by omega
  have plenty : deficit a b c+(9+1)≤expected a b c:=by omega
  have wide (i:Fin (L a b)) (h:8+(a-1)≤ i.val) :
      cut a (L a b) (deficit a b c) c (expected a b c) 9 i.val := by
    unfold cut
    rw [if_pos h]
    exact wide637 (by omega) bot top money (by omega) price i.isLt
  have thin (i:Fin (L a b)) (h:i.val<8+(a-1)) (q:ℕ)
      (hq:165*(L a b-i.val)≤20*(9*(L a b-i.val-q))) :
      twoTests (deficit a b c) c (expected a b c) i.val (9*(L a b-i.val-q)) := by
    apply (exactTwo (by omega) (show i.val≤deficit a b c by omega)).2
    intro p wp pe
    exact Move.quadratic9 (by omega) bot top long (by omega) (by omega) (by omega) price wp pe hq
  constructor
  · refine ⟨by decide,by omega,by omega,by omega,lo,(show L a b≤deficit a b c by omega),plenty,high,?_⟩
    intro i
    dsimp only
    split
    next h=>exact wide i h
    next h=>
      apply thin i (by omega)
      rw [show (9:ℕ)-1=8 by decide]
      by_cases k:10≤ i.val
      · have :=countHigh (a:=a) (k:=8) k
        by_cases j:i.val≤a+2
        · omega
        have more : 4≤cycleCount 8 a i.val:=by
          unfold cycleCount count30
          dsimp only
          split <;> omega
        omega
      omega
  intro big
  refine ⟨by decide,by omega,by omega,lo,(show L a b≤deficit a b c by omega),plenty,high,?_⟩
  intro i
  by_cases h:8+(a-1)≤ i.val
  · exact wide i h
  unfold cut
  rw [if_neg h]
  exact thin i (by omega) 8 (by omega)
#print axioms test637
end RectangularH3.Upper.Paper89
