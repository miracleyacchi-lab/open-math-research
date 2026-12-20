import ThirdPacketPlan96Next
import EarlyPureSlotLists98

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Pack all actual donor classes by one generic route compiler. A total
label allocation, rather than only a row-count inequality, is required. -/
noncomputable def purePlans98_of_grouped_next {I G J : Type} [Fintype I] [Fintype G]
    (d : I → J) [DecidableEq J]
    (A : I → G → ℕ) (M : I → ℕ) (Q : J → G → ℕ) (w : J → ℕ)
    (ok : I → G → Prop)
    (row : ∀ i, (∑ g, A i g)=M i)
    (col : ∀ j g, (∑ i : {i : I // d i=j}, A i.val g)=Q j g)
    (hsizes : ∀ i g, A i g=0 ∨ w (d i)+1≤A i g)
    (hlegal : ∀ i g, 0<A i g → ok i g) : PurePlans98 d M Q w ok := by
  classical
  intro j
  let T := {i : I // d i=j}
  let e := Fintype.equivFin T
  let A' (i : Fin (Fintype.card T)) (g : G) := A (e.symm i).val g
  let M' (i : Fin (Fintype.card T)) := M (e.symm i).val
  have col' (g : G) : (∑ i, A' i g)=Q j g := by
    calc
      _ = ∑ i : T, A i.val g := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = _ := col j g
  let p := physicalPacketPlan96_of_allocations_next (w j+1) (by omega) A' M' (Q j)
    (fun i g => ok (e.symm i).val g) (fun i => row (e.symm i).val) col'
    (fun i g => by simpa only [(e.symm i).property] using hsizes (e.symm i).val g)
    (fun i g h => hlegal (e.symm i).val g h)
  let restore : (Σ i, Fin (M' i)) ≃ (Σ i : T, Fin (M i.val)) :=
    Equiv.sigmaCongrLeft (β := fun i : T => Fin (M i.val)) e.symm
  refine ⟨p.Packet,p.sz,p.dst,fun t => e.symm (p.src t),p.start,p.addr,p.route.trans restore,
    p.sizes,p.address,?_,?_⟩
  · intro t k
    change e.symm (p.route (p.addr ⟨t,k⟩)).1 = e.symm (p.src t)
    rw [p.origin]
  · intro x
    exact p.legal x

#print axioms purePlans98_of_grouped_next
end RectangularH3.EarlyTransport46
