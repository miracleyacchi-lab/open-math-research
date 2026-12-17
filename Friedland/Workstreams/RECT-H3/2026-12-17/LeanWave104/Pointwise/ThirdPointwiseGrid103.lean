import ThirdPointwiseSignedDemand103
import EarlyPureNumericGrid102

namespace RectangularH3.ThirdGap.Pointwise
open scoped BigOperators
open EarlyTransport46

/-- A true pointwise arithmetic certificate gives the literal grid
conclusion via the already-proved numeric transport geometry theorem. -/
theorem grid_of_pointwise_mask103 {u : Cert} (checked : check u = true) :
    GridSpan u.a u.b (c u) (expected u.a u.b (c u)) := by
  let h := check_sound checked
  let A := numeric_transport_of_check103 checked
  let M := owners u
  let d := ownerClass u
  let Q (j : Fin 2) (g : Fin u.a) := receiverQ u (classWeight j) g.val
  let n (j : Fin 2) := (senderIndices u (classWeight j)).length
  let Smax (j : Fin 2) := (senders u (classWeight j)).foldl max 0
  let Qmax (j : Fin 2) := (targets u (classWeight j)).foldl max 0
  have ha : 0<u.a := by have hh := A.ha; omega
  have ha2 : 2≤u.a := by have hh := A.ha; omega
  have hE (g : Fin u.a) : c u-(M g+M ((finRotate u.a).symm g))=e u g.val := by
    simp only [M,owners,e,prev_val_eq103 ha2]
  have bm (g : Fin u.a) : M g≤u.b := (A.ownerWidth g).le
  have ct (g : Fin u.a) : M g+M ((finRotate u.a).symm g)<c u := by
    have he := A.slotsPositive g
    rw [← hE] at he
    omega
  have hW (i : Fin u.a) : classWeight (d i)=M i+M (finRotate u.a i)-u.b := by
    have hh := A.weight i
    have hb := bm (finRotate u.a i)
    change classWeight (d i)=M i-(u.b-M (finRotate u.a i)) at hh
    omega
  have rank_eq : R u = expected u.a u.b (c u) := check_critical_eq h
  rw [← rank_eq]
  have hi (j : Fin 2) (i : Fin (n j)) :
      (((u.a+n j-1)/n j)+1)*(2*(classWeight j+1)-1) ≤ M (A.cls j i).val := by
    have hn : 0<n j := by have hh := (A.quota j).1; dsimp [n]; omega
    rw [paper_sender_degree102 ha hn]
    simpa only [show 2*(classWeight j+1)-1=2*classWeight j+1 from by omega] using
      (A.quota j).2.2.2.2.2.1 i
  have hsize (g : Fin u.a) (j : Fin 2) :
      2*classWeight j+1 ≤ c u-(M g+M ((finRotate u.a).symm g)) := by
    rw [hE]
    exact A.slotWidth j g
  have hK (g : Fin u.a) : (∑ j : Fin 2, (classWeight j+1)*
      ((Q j g+(c u-(M g+M ((finRotate u.a).symm g)))-1)/(c u-(M g+M ((finRotate u.a).symm g)))))≤u.b-M g := by
    rw [hE]
    exact A.slotCap g
  have hX (g : Fin u.a) :
      ((((u.b-owners u g)*(c u-(owners u g+owners u ((finRotate u.a).symm g)))) : Nat) : Int) -
        ((((∑ i,owners u i)-owners u g-owners u ((finRotate u.a).symm g)) : Nat) : Int) ≤
          ∑ j : Fin 2, (classWeight j*Q j g : Nat) := by
    rw [signed_demand_eq_actual103 checked g]
    exact_mod_cast A.derivative g
  have hcost (j : Fin 2) : 2*(classWeight j+1)-1=2*classWeight j+1 := by omega
  exact grid_of_pure_numeric_transport102 A.ha M A.ownerTotal d Q n classWeight Smax Qmax A.cls
    (fun j => (A.quota j).1) (fun j => (A.quota j).2.1)
    (fun j => (A.quota j).2.2.1) (fun j => (A.quota j).2.2.2.1)
    (fun j => (A.quota j).2.2.2.2.1) hi
    (fun j => by rw [hcost j]; exact (A.quota j).2.2.2.2.2.2.1)
    (fun j => by rw [hcost j]; exact (A.quota j).2.2.2.2.2.2.2.1)
    (fun j => by rw [hcost j]; exact (A.quota j).2.2.2.2.2.2.2.2) bm ct A.fullPivot hW hsize hK hX

#print axioms grid_of_pointwise_mask103
end RectangularH3.ThirdGap.Pointwise
