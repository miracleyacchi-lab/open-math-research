import Fill651
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
variable {b m n j d w N F : ℕ} {s : Finset (Fin b)} {V : Mat b m}

def safe652 (m n j d w N F : ℕ) : Prop :=
  let z:=N/m
  let A:=n-z-d*(j-z)
  z<j ∧ z+d*(j-z)≤n ∧ F≤m*A+(N-m*z)*(d-1) ∧
    (w*(A+(d-1))+(A+(d-1)+z)*(d-j+1)<m*A+(N-m*z)*(d-1)+(A+(d-1)-1) ∨
      w*A+(A+(d-1)+z)*(d-j+1)<m*A+(A+(d-1)-1))
instance decSafe652 (m n j d w N F : ℕ) : Decidable (safe652 m n j d w N F) := by
  unfold safe652;dsimp only;infer_instance

theorem arrange652 (hm : 0<m) (hd : 1≤d) (sc : s.card=n) (f g : Fin b → ℕ)
    (vc : ∀ i∈s,f i≤m) (width : ∀ i∈s,f i+g i≤w+1)
    (row : ∀ i∈s,g i≤d-j+1) (nf : ∑ i∈s,f i=N) (ng : ∑ i∈s,g i=F) (h : safe652 m n j d w N F) :
    ∃ V O : Mat b m, (∀ i∈s,(V i).card=f i ∧ (O i).card=g i ∧ Disjoint (O i) (V i)) ∧
      ∀ t,d*(j-load s V t)+load s V t+load s O t≤s.card := by
  obtain ⟨V,hv,bal⟩:=balance s f vc
  have vol : ∑ t,load s V t=N:=by
    rw [total,←nf];exact sum_congr rfl hv
  let z:=N/m
  let A:=n-z-d*(j-z)
  let C (t : Fin m):=A+(load s V t-z)*(d-1)
  have floor : m*z≤N:=Nat.mul_div_le _ _
  have ceil : N<m*(z+1):=by rw [Nat.mul_comm];exact (Nat.div_lt_iff_lt_mul hm).mp (by unfold z;omega)
  have vv:=tight bal (vol.symm ▸ floor : m*z≤∑ t,load s V t) (by rw [vol];exact ceil)
  obtain ⟨lt,enough,budget,pay⟩:=h
  change z<j at lt
  change z+d*(j-z)≤n at enough
  have lim : ∀ t,C t≤A+(d-1) := by
    intro t
    have :=vv t
    apply Nat.add_le_add_left
    simpa using Nat.mul_le_mul_right (d-1) (show load s V t-z≤1 by omega)
  have tot : ∑ t,C t=m*A+(N-m*z)*(d-1):=by
    have e : ∑ t,(load s V t-z)=N-m*z := by
      have y : ∑ t,(load s V t-z+z)=N := by
        rw [←vol];exact sum_congr rfl (fun t _=>Nat.sub_add_cancel (vv t).1)
      rw [sum_add_distrib,sum_const,card_fin,smul_eq_mul] at y
      omega
    unfold C
    rw [sum_add_distrib,sum_const,card_fin,smul_eq_mul,←sum_mul,e]
  have gain : reserve C w (A+(d-1)) z (d-j+1):=by
    refine ⟨by omega,?_⟩
    rcases pay with pay|pay
    · exact ⟨C,A+(d-1),fun _=>le_rfl,lim,by rw [tot];exact pay⟩
    refine ⟨fun _=>A,A,fun t=>Nat.le_add_right ..,fun _=>le_rfl,?_⟩
    rw [sum_const,card_fin,smul_eq_mul]
    exact pay
  obtain ⟨O,eq,cap⟩:=fill (v:=w) s V g C lim (fun t=>(vv t).2)
    (fun i hi=>by rw [hv i hi];exact width i hi) row (by rw [ng,tot];exact budget)
    gain
  refine ⟨V,O,fun i hi=>⟨hv i hi,eq i hi⟩,?_⟩
  intro t
  have a:=cap t
  have u:=vv t
  unfold C A at a
  rw [sc]
  rcases (show load s V t=z ∨ load s V t=z+1 by omega) with k|k
  · rw [k,Nat.sub_self,Nat.zero_mul] at a;rw [k];omega
  rw [k,show z+1-z=1 by omega,Nat.one_mul] at a
  rw [k]
  have id : d*(j-z)=d*(j-(z+1))+d:=by
    conv => lhs;rw [show j-z=j-(z+1)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega
#print axioms arrange652
end RectangularH3.Upper.Move
