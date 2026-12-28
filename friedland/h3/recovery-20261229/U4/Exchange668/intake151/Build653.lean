import Assign652
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 12500000
set_option maxRecDepth 100000
variable {a b m n j d r : ℕ}

theorem build653 {q p : Fin b → ℕ} {ell : Fin b}
    (hj : 2≤j) (ka : j+1<a) (hd : j+1≤d) (up : d+2≤a)
    (height : ∀ i,j≤q i ∧ q i≤d)
    (pe : p ell=0) (bounds : ∀ i,i≠ell → 1≤p i ∧ p i≤2)
    (pay : j*j≤∑ i,p i)
    (enough : safe652 (a-(j+1)) (b-1) j d (d-j+(d-j+1)-1)
      (∑ i ∈ univ.erase ell, (q i-j)) (∑ i ∈ univ.erase ell, (d-j-1+p i))) :
    ∃ (P : Fin b → ℕ) (U V : Mat b (a-(j+1))),
    P ell=0 ∧ U ell=∅ ∧ V ell=∅ ∧ j*j≤∑ i,P i ∧
    (∀ t,q ell*(j-(univ.filter (fun i=>t∈V i)).card) ≤ (univ.filter (fun i=>t∈U i)).card) ∧
    ∀ i, i≠ell → Disjoint (U i) (V i) ∧ P i+(V i).card≤q i ∧ P i≤j ∧
      (U i).card+q i≤a ∧ P i+(U i).card+(V i).card+q ell≤a ∧
      P i+(U i).card+(V i).card+1+(j+1+(V i).card-q i)*(q ell-1)≤a := by
  let s:=univ.erase ell
  have card : s.card=b-1:=by unfold s;rw [card_erase_of_mem (mem_univ _),card_fin]
  have pp (i : Fin b) (h:i∈s) := bounds i (mem_erase.mp h).1
  obtain ⟨V,O,cost,cap⟩:=arrange652 (by omega) (by omega) card (fun i=>q i-j) (fun i=>d-j-1+p i)
    (fun i _=>by have :=height i;omega) (fun i h=>by have :=height i;have :=pp i h;omega)
    (fun i h=>by have :=pp i h;omega) rfl rfl enough
  let U : Mat b (a-(j+1)):=fun i=>(V i ∪ O i)ᶜ
  refine ⟨p,Function.update U ell ∅,Function.update V ell ∅,pe,by simp,by simp,pay,?_,?_⟩
  · intro t
    rw [eraseLoad,eraseLoad]
    have v:=minusLoad s V O t (fun i hi=>(cost i hi).2.2)
    have y:=(Nat.mul_le_mul_right (j-load s V t) (height ell).2)
    change q ell*(j-load s V t) ≤ load s U t
    change load s U t + _ + _ = s.card at v
    have :=cap t
    omega
  intro i hi
  rw [Function.update_of_ne hi,Function.update_of_ne hi]
  obtain ⟨cv,co,dis⟩:=cost i (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have u : (U i).card+(V i).card+(O i).card=a-(j+1):=by
    have h:=(card_union_of_disjoint dis.symm)
    have l:=card_le_univ (V i ∪ O i)
    rw [Fintype.card_fin] at l
    unfold U
    rw [card_compl,Fintype.card_fin]
    omega
  have :=bounds i hi
  have :=height i
  have :=height ell
  refine ⟨disjoint_left.mpr (fun t e w=>mem_compl.mp e (mem_union.mpr (.inl w))),by omega,by omega,by omega,by omega,?_⟩
  rw [show j+1+(V i).card-q i=1 by omega,Nat.one_mul]
  omega
#print axioms build653
end RectangularH3.Upper.Move
