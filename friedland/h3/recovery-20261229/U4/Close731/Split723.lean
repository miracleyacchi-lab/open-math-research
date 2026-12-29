import Eight721
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 90000
variable {b m A : ℕ} {s : Finset (Fin b)}

/-- Reserve the long omitted rows first. Next fill all columns of V exactly,
    then use their complementary positions for the short omitted rows. -/
theorem split723 (hm:38≤m) (ha:5≤A) (s:Finset (Fin b)) (h f g:Fin b→ℕ)
    (rows:∀i∈s,h i≤19 ∧ f i≤7 ∧ g i≤7 ∧ f i+g i≤13 ∧ (h i=0 ∨ g i=0))
    (few:(∑i∈s,h i)≤5*m) (exactV:(∑i∈s,f i)=7*m)
    (cash:(∑i∈s,h i)+(∑i∈s,g i)≤m*A) (price:12*A+(A+6)*7+(∑i∈s,h i)<m*A+(A-1)) :
    ∃ V O : Mat b m, (∀i∈s,(V i).card=f i ∧ (O i).card=h i+g i ∧ Disjoint (O i) (V i)) ∧
      ∀t, load s V t=7 ∧ load s O t≤A := by
  obtain ⟨W,hw,z,bal⟩:=balance (m:=m) s h (fun i hi=>(rows i hi).1.trans (by omega))
  have wh : ∑t,load s W t=∑i∈s,h i:=(total s W).trans (sum_congr rfl hw)
  have w5 (t) : load s W t≤5:=by
    by_contra! bad
    have k:=bal t
    have over : (∑ _u:Fin m,(5:ℕ))<∑u,load s W u :=
      sum_lt_sum (fun u _=>by have :=bal u;omega) ⟨t,mem_univ t,bad⟩
    rw [sum_const,card_fin,smul_eq_mul,Nat.mul_comm,wh] at over
    omega
  have room:reserve (fun _ : Fin m=>7) 25 7 4 7:=by
    refine ⟨by decide,fun _=>7,7,fun _=>le_rfl,fun _=>le_rfl,?_⟩
    rw [sum_const,card_fin,smul_eq_mul];omega
  obtain ⟨V,vert,lim⟩:=fill s W f (fun _=>7) (fun _=>le_rfl) w5
    (fun i hi=>by rw [hw i hi];have :=rows i hi;omega)
    (fun i hi=>(rows i hi).2.1) (by rw [sum_const,card_fin,smul_eq_mul,exactV,Nat.mul_comm]) room
  have flat (t):load s V t=7:=by
    by_contra bad
    have vs:=sum_lt_sum (s:=univ) (g:=fun _=>7) (fun u _=>lim u)
      ⟨t,mem_univ t,lt_of_le_of_ne (lim t) bad⟩
    rw [total,sum_congr rfl (fun i hi=>(vert i hi).1),exactV,sum_const,card_fin,smul_eq_mul,Nat.mul_comm] at vs
    omega
  let C:Fin m→ℕ:=fun t=>A-load s W t
  have eq : (∑t,C t)+(∑i∈s,h i)=m*A:=by
    rw [←wh,←sum_add_distrib]
    have step (t): C t+load s W t=A:=Nat.sub_add_cancel ((w5 t).trans ha)
    simp only [step,sum_const,card_fin,smul_eq_mul]
  have top(t):C t≤A:=Nat.sub_le .. 
  have rest:reserve C 12 A 6 7:=⟨by decide,C,A,fun _=>le_rfl,top,by omega⟩
  obtain ⟨B,blue,cap⟩:=fill s V g C top lim
    (fun i hi=>by rw [(vert i hi).1];exact (rows i hi).2.2.2.1)
    (fun i hi=>(rows i hi).2.2.1) (by omega) rest
  let O:Mat b m:=fun i=>W i ∪ B i
  refine ⟨V,O,?_,fun t=>⟨flat t,?_⟩⟩
  · intro i hi
    have dy:Disjoint (W i) (B i):=by
      rcases (rows i hi).2.2.2.2 with hz|gz
      · rw [card_eq_zero.mp ((hw i hi).trans hz)];simp
      rw [card_eq_zero.mp ((blue i hi).1.trans gz)];simp
    refine ⟨(vert i hi).1,?_,disjoint_union_left.mpr ⟨(vert i hi).2.symm,(blue i hi).2⟩⟩
    unfold O;rw [card_union_of_disjoint dy,hw i hi,(blue i hi).1]
  have lt : load s O t≤load s W t+load s B t:=by
    unfold load
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i hi
    obtain ⟨si,x⟩:=mem_filter.mp hi
    exact mem_union.mpr ((mem_union.mp x).imp (fun k=>mem_filter.mpr ⟨si,k⟩) (fun k=>mem_filter.mpr ⟨si,k⟩))
  have ct:=cap t
  unfold C at ct
  have :=w5 t
  omega
#print axioms split723
end RectangularH3.Upper.Move
