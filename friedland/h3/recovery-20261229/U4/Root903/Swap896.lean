import Swap895
import LocalBridge
import RoutedRoute
namespace RectangularH3.Swap895Bridge
open V24Central.Paired70 Check317 Broad331 Distant321 LocalBridge
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8600000
set_option maxRecDepth 92000
variable {a b c r z s : ℕ}

theorem clear (m i : Fin c) (G : Equiv.Perm (Fin c))
    (eq : ∀ i,(G i).val=Swap895.W c s i.val)
    (h : Swap895.clear c s m.val i.val) :
    i≠m ∧ i≠G (P m) ∧ i≠N m := by
  unfold Swap895.clear at h
  rw [stepP,←eq,stepN] at h
  exact ⟨fun e=>h.1 (congrArg Fin.val e),fun e=>h.2.1 (congrArg Fin.val e),
    fun e=>h.2.2 (congrArg Fin.val e)⟩
theorem fromCheck (w : Swap895.check s a b c r z=true) : GridSpan a b c r := by
  obtain ⟨⟨hc,ab⟩,rows⟩ := Swap895.read w
  let M : Fin c → Fin c := fun i => ⟨mate z i.val,(rows i.val i.isLt).1⟩
  let W : Equiv.Perm (Fin c) :=
    { toFun := fun i=>⟨Swap895.W c s i.val,(rows i.val i.isLt).2.2.2.1⟩
      invFun := fun i=>⟨Swap895.back c s i.val,(rows i.val i.isLt).2.2.2.2.1⟩
      left_inv := fun i=> Fin.ext (rows i.val i.isLt).2.2.2.2.2.1
      right_inv := fun i=> Fin.ext (rows i.val i.isLt).2.2.2.2.2.2.1 }
  have eq (i : Fin c) : (W i).val=Swap895.W c s i.val:=rfl
  have ap (i : Fin c) : W i≠i ∧ W (P i)≠i ∧ W i≠W (P i) ∧
      N i≠i ∧ N i≠W i ∧ N i≠W (P i) := by
    have w := (rows i.val i.isLt).2.2.2.2.2.2.2.1
    unfold Swap895.apart at w
    dsimp only at w
    rw [stepP, stepN,←eq,←eq] at w
    omega
  let H := fun i : Fin c => K z i.val
  let F := fun i : Fin c => amount z i.val
  let D := fun i : Fin c => mark z i.val
  let T := fun i : Fin c => net z i.val
  have row (i : Fin c) :
      M (M i)=i ∧ (D i=1 → D (M i)=0) ∧
      (D (M i)=1 → ∀ j, j=i ∨ j=W i ∨ j=W (P i) →
        j≠M i ∧ j≠W (P (M i)) ∧ j≠N (M i)) ∧
      T i+r=c*H i+T (finRotate c i) ∧ 5≤H i ∧ H i+H (W i)+H (W (P i))+3≤b ∧ 2*H i≤a ∧
      (2*F i≤H (W i)*(H (W i)-1) ∧
        (D i=1 ∨ D (N i)=1 → 1≤F i ∧ F i≠2 ∧ 2*F i+2≠H (W i)*(H (W i)-1))) ∧
      (a-H i)*(b-H i)+D i≤r-H i+(H (W i)*(H (W i)-1)-2*F i)+2*F (P i)+D (M i) := by
    have h := rows i.val i.isLt
    unfold Swap895.valid at h
    dsimp only at h
    rw [stepP,stepN] at h
    obtain ⟨_,inv,solo,_,_,_,_,_,far,price,low,room,wide,cap,live,cost⟩ := h
    refine ⟨Fin.ext inv,solo,?_,price,low,room,wide,⟨cap,live⟩,cost⟩
    intro f j v
    have t := far f
    rcases v with rfl|rfl|rfl
    · exact clear _ _ W eq t.1
    · exact clear _ _ W eq t.2.1
    exact clear _ _ W eq t.2.2
  have total : (∑ i,H i)=r := by
    have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=>(row i).2.2.2.1)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp (finRotate c) T,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_fin,←Finset.mul_sum] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<c) (by omega)
  have low (i : Fin c) := (row i).2.2.2.2.1
  have select (i : Fin c) : ∃ S : Finset ℕ, S⊆Finset.range (H (W i)) ∧ (D i=1 ∨ D (N i)=1 → 1∈S) ∧
      (∑ j∈S,2*j)=2*F i := by
    have e := (row i).2.2.2.2.2.2.2.1
    exact localSelect (low _) e.1 e.2
  choose S sub one take using select
  have width (i j : Fin c) : H i+H j≤a := by
    have hi := (row i).2.2.2.2.2.2.1
    have hj := (row j).2.2.2.2.2.2.1
    omega
  let plan : RoutedPlan a b c r :=
    ⟨H,F,S,D,fun i=>by unfold D mark;omega,M,fun i=>(row i).1,fun i=>(row i).2.1,W,ap,
      fun i=>(row i).2.2.1,hc,total,low,fun i=>(row i).2.2.2.2.2.1,width,ab,sub,one,take,
      fun i=>(row i).2.2.2.2.2.2.2.2⟩
  exact plan.grid

def matched (a b c r : ℕ) := ∃ s z,Swap895.check s a b c r z=true
theorem hit (h : matched a b c r) : GridSpan a b c r := by
  obtain ⟨_,_,m⟩:=h
  exact fromCheck m
#print axioms fromCheck
#print axioms hit
end
end RectangularH3.Swap895Bridge
