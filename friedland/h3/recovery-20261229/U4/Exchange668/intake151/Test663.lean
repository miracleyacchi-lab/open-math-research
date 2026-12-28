import Quad662
import Pencil530
namespace RectangularH3.Upper.Paper89
open V24U2
set_option Elab.async false
set_option maxHeartbeats 19100000
set_option maxRecDepth 118000
variable {a b l E e r w c p : ℕ}

theorem cash663 (ha : 48≤a) (ab : a≤b) (hb : 245≤b) (lo : L a b<c)
    (bot : 9*L a b≤deficit a b c)
    (top : deficit a b c≤10*L a b) :
    let l:=L a b
    23*l≤expected a b c ∧ 15*l≤5*c ∧ 135*(a+9)+33*l≤20*c ∧
    175*(a+9)+13*l≤20*c ∧ c*deficit a b c≤expected a b c*l := by
  intro l
  have ll : l+2=a+b:=by unfold l L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have v:=Nat.zero_le ((a-48)*(b-245))
  have span : 245*a+48*b≤a*b+48*245:=by
    zify [ha,hb] at v ⊢
    nlinarith only [v]
  have cap : deficit a b c≤10*l:=top
  have z:=congrArg (fun n=>c*n) eq
  obtain ⟨s,t⟩:=CrossRange.rawVolume (by omega) ab lo.le
  change c*a*b≤expected a b c*(c+l) at s
  change expected a b c*(c+l)<c*a*b+(c+l) at t
  have price : c*deficit a b c≤expected a b c*l:=by nlinarith only [s,z]
  by_cases small : c≤8*l
  · have pay : expected a b c < 10*c+9:=by
      apply Nat.lt_of_mul_lt_mul_right (a:=l)
      nlinarith only [z,t,Nat.mul_le_mul_left c cap,small]
    exact ⟨by omega,by omega,by omega,by omega,price⟩
  exact ⟨by omega,by omega,by omega,by omega,price⟩

theorem test663 (ha : 48≤a) (ab : a≤b) (hb : 245≤b) (lo : L a b<c)
    (bot : 9*L a b≤deficit a b c) (top : deficit a b c≤10*L a b) :
    cycleTest49 a b c (expected a b c) 12 ∧ (245≤b → Test a b c (expected a b c) 12) := by
  have ll : L a b+2=a+b:=by unfold L;omega
  obtain ⟨money,long,f,g,price⟩:=cash663 ha ab hb lo bot top
  have high : deficit a b c ≤ 12*(L a b-12+1):=by omega
  have plenty : deficit a b c+(12+1)≤expected a b c:=by omega
  have wide (i:Fin (L a b)) (h:11+(a-1)≤ i.val) :
      cut a (L a b) (deficit a b c) c (expected a b c) 12 i.val := by
    unfold cut
    rw [if_pos h]
    apply Ridge.large (by omega) (by omega) (by omega) (by omega) (by omega) _ price i.isLt
    exact Nat.mul_le_mul (by omega) (by omega)
  have thin (i:Fin (L a b)) (h:i.val<11+(a-1)) (q:ℕ)
      (hq:225*(L a b-i.val)≤20*(12*(L a b-i.val-q))) :
      twoTests (deficit a b c) c (expected a b c) i.val (12*(L a b-i.val-q)) := by
    apply (exactTwo (by omega) (show i.val≤deficit a b c by omega)).2
    intro p wp pe
    exact Move.quadratic12 (by omega) bot top long (by omega) (by omega) (by omega) price wp pe hq
  constructor
  · refine ⟨by decide,by omega,by omega,by omega,lo,(show L a b≤deficit a b c by omega),plenty,high,?_⟩
    intro i
    dsimp only
    split
    next h=>exact wide i h
    next h=>
      apply thin i (by omega)
      have bound : 11-cycleCount 11 a i.val≤11:=Nat.sub_le ..
      omega
  intro big
  refine ⟨by decide,by omega,by omega,lo,(show L a b≤deficit a b c by omega),plenty,high,?_⟩
  intro i
  by_cases h:11+(a-1)≤ i.val
  · exact wide i h
  unfold cut
  rw [if_neg h]
  exact thin i (by omega) 11 (by omega)
#print axioms test663
end RectangularH3.Upper.Paper89
