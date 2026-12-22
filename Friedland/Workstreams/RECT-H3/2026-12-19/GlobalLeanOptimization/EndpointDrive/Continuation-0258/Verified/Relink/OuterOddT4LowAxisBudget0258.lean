import OuterOddT4SymbolicBudget0258

namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

def extra0258 (h:ℕ) : ℕ := 6-h
def receiver0258 (h:ℕ) (hh:4≤h) : Fin (A h) := ⟨h+1,by unfold A;omega⟩
def Qsmall0258 (h m:ℕ) (hh:4≤h) (j:Fin 2) (g:Fin (A h)) : ℕ :=
  if j.val=0 then
    recv h (h+extra0258 h) 6 (m-6) g - (if g=receiver0258 h hh then extra0258 h else 0)
  else recv h (m+2-10*h) (m-2) 14 g

theorem qsums_small0258 {h m : ℕ} (hh : 4≤h) (hm : 14*h+12≤m) (j : Fin 2) :
    (∑ g,Qsmall0258 h m hh j g)=if j.val=0 then h*(m+1) else (h+1)*(m+2) := by
  fin_cases j
  · simp only [Qsmall0258,if_true]
    let f := recv h (h+extra0258 h) 6 (m-6)
    have hb (g : Fin (A h)) : (if g=receiver0258 h hh then extra0258 h else 0)≤f g := by
      by_cases he : g=receiver0258 h hh
      · subst g
        rw [if_pos rfl]
        have hef : f (receiver0258 h hh)=m-6 := by
          change (if h+1=0 then h+extra0258 h else if h+1≤h then 6 else m-6)=m-6
          rw [if_neg (show h+1≠0 by omega),if_neg (show ¬ (h + 1 ≤ h) by omega)]
        rw [hef]
        unfold extra0258
        omega
      · simp [he]
    change (∑ g, (f g - (if g=receiver0258 h hh then extra0258 h else 0)))=h*(m+1)
    have he := Finset.sum_add_distrib (s:=Finset.univ)
      (f:=fun g : Fin (A h) => f g-(if g=receiver0258 h hh then extra0258 h else 0))
      (g:=fun g : Fin (A h) => if g=receiver0258 h hh then extra0258 h else 0)
    simp only [Nat.sub_add_cancel (hb _),Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
    change (∑ g, recv h (h+extra0258 h) 6 (m-6) g)=_ at he
    rw [sum_recv] at he
    have hpoly : h*6+h*(m-6)=h*m := by rw [←Nat.mul_add,show 6+(m-6)=m by omega]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · simp only [Qsmall0258,one_ne_zero,if_false]
    rw [sum_recv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 2≤m by omega),Nat.cast_sub (show 10*h≤m+2 by omega)]
    ring

theorem odd_t4_x_nat_small0258 {h m u v q0 q1 : Nat}
    (ha : 4≤h) (hm : 14*h+12≤m)
    (hu : u≤3) (hv : v≤3)
    (hc : (u+v=2 ∧ q0=6 ∧ q1=m-2) ∨
          (u+v=4 ∧ 1≤u ∧ ((h≤q0 ∧ q1=m+2-10*h) ∨ (m-8≤q0 ∧ q1=14)))) :
    (2*m+1-(m+u))*(2*m+(h+h+1)+3-((m+u)+(m+v))) ≤
      q0+3*q1+((h+h+1)*m+3*h+2-(m+u)-(m+v)) := by
  have hbig : 9*m≤(h+h+1)*m := Nat.mul_le_mul_right m (by omega)
  have hmul : (h+h+1)*m = 2*h*m+m := by ring
  have hrem : (h+h+1)*m+3*h+2 ≥ (m+u)+(m+v) := by omega
  rcases hc with ⟨hp,rfl,rfl⟩ | ⟨hp,hu',hq⟩
  · have ht : 2*m+(h+h+1)+3-((m+u)+(m+v))=2*h+2 := by omega
    rw [ht]
    have hk := Nat.mul_le_mul_right (2*h+2) (show 2*m+1-(m+u)≤m+1 by omega)
    apply hk.trans
    have hf : (m+1)*(2*h+2)=2*h*m+2*m+2*h+2 := by ring
    rw [hf]
    omega
  · have ht : 2*m+(h+h+1)+3-((m+u)+(m+v))=2*h := by omega
    rw [ht]
    have hk := Nat.mul_le_mul_right (2*h) (show 2*m+1-(m+u)≤m by omega)
    apply hk.trans
    have hf : m*(2*h)=2*h*m := by ring
    rw [hf]
    rcases hq with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

theorem qsmall_zero_eval0258 {h m : ℕ} (hh:4≤h) (g:Fin (A h)) :
    Qsmall0258 h m hh 0 g =
      (if g.val=0 then h+extra0258 h else if g.val≤h then 6
       else if g=receiver0258 h hh then m-6-extra0258 h else m-6) := by
  by_cases he : g=receiver0258 h hh
  · subst g
    have h0 : (receiver0258 h hh).val≠0 := by change h+1≠0;omega
    have h1 : ¬ (receiver0258 h hh).val≤h := by change ¬ (h+1≤h);omega
    simp [Qsmall0258,recv,h0,h1]
  · simp [Qsmall0258,recv,he]

theorem qsmall_bounds0258 {h m : ℕ} (hh:4≤h) (hm:14*h+12≤m) (j:Fin 2) (g:Fin (A h)) :
    Qsmall0258 h m hh j g ≤ m ∧ 2*(2*(w j+1)-1)≤Qsmall0258 h m hh j g := by
  fin_cases j
  · change Qsmall0258 h m hh 0 g≤m ∧ 6≤Qsmall0258 h m hh 0 g
    rw [qsmall_zero_eval0258]
    unfold extra0258
    split_ifs <;> omega
  · change recv h (m+2-10*h) (m-2) 14 g≤m ∧ 14≤recv h (m+2-10*h) (m-2) 14 g
    unfold recv
    split_ifs <;> omega

#print axioms qsmall_bounds0258
#print axioms qsums_small0258
#print axioms odd_t4_x_nat_small0258
end RectangularH3.EarlyTransport46.OuterOddT4
