import MultiPhysical
import U2Front109
namespace RectangularH3.U2Jan.MultiCenter
open Boundary
set_option maxHeartbeats 7000000
set_option Elab.async false
variable {a b t r:ℕ}

def EvenHalf (a b r:ℕ) := (a%2=0 ∧ a∣2*r) ∨ (b%2=0 ∧ b∣2*r)

theorem band (co:Core a b t) :
    a*b<2*expected a b (a+b-2+t) ∧ 3*expected a b (a+b-2+t)≤2*(a*b) := by
  obtain ⟨ha,aa,hb,ht,cap,_⟩:=co
  let L:=a+b-2
  let c:=L+t
  let d:=a+b+c-2
  have pd : 0<d := by unfold d;omega
  have dc : d=L+c := by unfold d L;omega
  have hl : L+5≤c := by unfold c;omega
  have hh : c+6≤2*L := by unfold c L;omega
  have lower:=Nat.mul_le_mul_right b ha
  let R:=expected a b c
  have h1 : a*b*c≤R*d := HalfPlane.dimension (by omega)
  have h2 : R*d≤a*b*c+d-1 := by
    unfold R expected
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_mul_le_self _ _
  change a*b<2*R ∧ 3*R≤2*(a*b)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=d)
    have h := Nat.mul_lt_mul_of_pos_left (show d<2*c by omega) (show 0<a*b by omega)
    rw [Nat.mul_left_comm (a*b) 2] at h
    rw [Nat.mul_assoc 2 R d]
    omega
  · apply Nat.le_of_mul_le_mul_right _ pd
    have h:= Nat.mul_le_mul_left (a*b) (show 3*c+6≤2*d by omega)
    rw [Nat.mul_add,Nat.mul_left_comm (a*b) 3,Nat.mul_left_comm (a*b) 2] at h
    rw [Nat.mul_assoc 3 R d,Nat.mul_assoc 2 (a*b) d]
    have sz : 3*d≤6*(a*b) := by unfold L at hh dc;omega
    omega

theorem fit (ha:5≤a) (hb:5≤b) (big:8≤a ∨ 7≤b) (he:a%2=0)
    (hv:a∣2*r) (low:a*b<2*r) (high:3*r≤2*(a*b)) :
    MultiPlane.axis a b r=true := by
  let s:=a/2
  have hs:3≤s := by unfold s;omega
  have aa:a=2*s := by unfold s;omega
  obtain ⟨m,eq⟩:=hv
  have rr:r=s*m := by rw [aa,Nat.mul_assoc] at eq;omega
  have bm:b<m := Nat.lt_of_mul_lt_mul_left (low.trans_eq eq)
  have upper:3*m≤4*b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<a by omega)
    rw [Nat.mul_left_comm a 3,Nat.mul_left_comm a 4]
    omega
  let K:=2*b-m-2
  have pos:0<K := by unfold K;omega
  have q : (m-b)/K+3≤s := by
    by_cases h:4≤s
    · have hq:(m-b)/K<2:=(Nat.div_lt_iff_lt_mul pos).mpr (by unfold K;omega)
      omega
    · have hq:(m-b)/K<1:=(Nat.div_lt_iff_lt_mul pos).mpr (by unfold K;omega)
      omega
  have ms:r/s=m := by rw [rr,Nat.mul_div_cancel_left _ (by omega)]
  unfold MultiPlane.axis
  dsimp only
  change decide (a=2*s ∧ r=s*(r/s) ∧ b<r/s ∧ r/s+2<2*b ∧
    (r/s-b)/(2*b-r/s-2)+3≤s)=true
  apply decide_eq_true
  rw [ms]
  exact ⟨aa,rr,bm,by omega,q⟩

theorem central (co:Core a b t) (e:EvenHalf a b (expected a b (a+b-2+t))) :
    Goal a b t := by
  have ha:=co.1
  have hb:=co.2.2.1
  obtain ⟨lo,hi⟩:=band co
  apply MultiPlane.sound
  apply Bool.or_eq_true_iff.mpr
  rcases e with ⟨even,div⟩|⟨even,div⟩
  · exact .inl (fit ha (by omega) (by omega) even div lo hi)
  · right
    apply fit (by omega) ha (by omega) even div <;> rw [Nat.mul_comm b a] <;> assumption

theorem central_iff (P : ℕ → ℕ → ℕ → Prop) :
    (∀ a b t, P a b t → Core a b t → ¬Edge a b t → Goal a b t) ↔
    (∀ a b t, P a b t → Front109.Upper a b t →
       ¬EvenHalf a b (expected a b (a+b-2+t)) →
       MultiPlane.check a b (a+b-2+t)=false → Goal a b t) := by
  rw [Front109.central_iff P]
  refine ⟨fun h a b t p o _ _ => h a b t p o,?_⟩
  intro h a b t p o
  by_cases e:EvenHalf a b (expected a b (a+b-2+t))
  · exact central o.1.1 e
  cases he : MultiPlane.check a b (a+b-2+t) with
  | false => exact h a b t p o e he
  | true => exact MultiPlane.sound he

#print axioms band
#print axioms fit
#print axioms central
#print axioms central_iff
end RectangularH3.U2Jan.MultiCenter
