import SixOneActualSourcePacketRate
import Mathlib.Tactic.FinCases
namespace RectangularH3.FirstAxes.SixOne
open Function
noncomputable section
structure ActualD1PacketDatum where
  target : Fin 6
  node : ℂ
  speed : ℂ

def actualEvenPacketDatum {k s : ℕ} (hk : 9≤k)
    (nodeA speedA : (i : Fin 3) → Fin (d1ActualPA k s i) → ℂ)
    (nodeB : (i : Fin 3) → Fin (d1ActualPB k s i) → ℂ)
    (i : Fin 3) (j : Fin (d1ActualM k s (actualD1EvenOwner i))) : ActualD1PacketDatum :=
  ((actualD1PhysicalPacketPartitionA (s:=s) hk i).symm j).elim
    (fun x => ⟨d1ActualA i,nodeA i x,speedA i x⟩)
    (fun x => ⟨d1ActualB i,nodeB i x,nodeB i x⟩)

theorem actualEvenOwner_injective_stitch : Injective actualD1EvenOwner := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 2*i.val=2*j.val at hv
  omega

noncomputable def actualStitchedPacketDatum {k s : ℕ} (hk : 9≤k)
    (nodeA speedA : (i : Fin 3) → Fin (d1ActualPA k s i) → ℂ)
    (nodeB : (i : Fin 3) → Fin (d1ActualPB k s i) → ℂ)
    (l : ActualD1Label k s) : ActualD1PacketDatum := by
  classical
  exact if h : ∃ i, actualD1EvenOwner i=l.1 then
    actualEvenPacketDatum hk nodeA speedA nodeB (Classical.choose h)
      (finCongr (congrArg (d1ActualM k s) (Classical.choose_spec h).symm) l.2)
  else ⟨l.1,(l.2.val:ℂ),0⟩

theorem actualStitchedPacketDatum_even {k s : ℕ} (hk : 9≤k)
    (nodeA speedA : (i : Fin 3) → Fin (d1ActualPA k s i) → ℂ)
    (nodeB : (i : Fin 3) → Fin (d1ActualPB k s i) → ℂ)
    (i : Fin 3) (l : Fin (d1ActualM k s (actualD1EvenOwner i))) :
    actualStitchedPacketDatum hk nodeA speedA nodeB ⟨actualD1EvenOwner i,l⟩ =
      actualEvenPacketDatum hk nodeA speedA nodeB i l := by
  classical
  have h : ∃ j, actualD1EvenOwner j=actualD1EvenOwner i := ⟨i,rfl⟩
  unfold actualStitchedPacketDatum
  rw [dif_pos h]
  have hcast (j : Fin 3) (hj : actualD1EvenOwner j = actualD1EvenOwner i) :
      actualEvenPacketDatum hk nodeA speedA nodeB j
        (finCongr (congrArg (d1ActualM k s) hj.symm) l) =
      actualEvenPacketDatum hk nodeA speedA nodeB i l := by
    obtain rfl := actualEvenOwner_injective_stitch hj
    rfl
  exact hcast (Classical.choose h) (Classical.choose_spec h)

theorem actualStitchedPacketDatum_odd {k s : ℕ} (hk : 9≤k)
    (nodeA speedA : (i : Fin 3) → Fin (d1ActualPA k s i) → ℂ)
    (nodeB : (i : Fin 3) → Fin (d1ActualPB k s i) → ℂ)
    (g : Fin 6) (l : Fin (d1ActualM k s g)) (ho : g.val%2=1) :
    actualStitchedPacketDatum hk nodeA speedA nodeB ⟨g,l⟩ = ⟨g,(l.val:ℂ),0⟩ := by
  classical
  unfold actualStitchedPacketDatum
  rw [dif_neg]
  rintro ⟨j,hj⟩
  have hv := congrArg Fin.val hj
  change 2*j.val=g.val at hv
  omega

theorem actualPartitionRate_left {P F L N G : Type*} [DecidableEq G]
    (p : P ⊕ F ≃ L) (ca cb : G) (hc : ca ≠ cb)
    (na va : P → ℂ) (nb' vb : F → ℂ) (nb : P → N → L) (d : P) (j : N) :
    let target := fun l => (p.symm l).elim (fun _ => ca) (fun _ => cb)
    let nodes := fun l => (p.symm l).elim na nb'
    let speed := fun l => (p.symm l).elim va vb
    let ev := fun x => p (Sum.inl x)
    let sel := fun l => (p.symm l).elim (fun _ => true) (fun _ => false)
    (if target (nb d j)=target (ev d) then
      (actualPacketVelocity target speed (nb d j) ca -
       actualPacketVelocity target speed (ev d) ca) /
       (nodes (nb d j) - nodes (ev d)) else 0) =
    actualSourceRate sel ev nb
      (fun l => (p.symm l).elim na (fun _ => 0))
      (fun l => (p.symm l).elim va (fun _ => 0)) d j := by
  dsimp only
  unfold actualPacketVelocity actualSourceRate
  dsimp only
  have hh : (∃ q, p.symm (nb d j) = Sum.inl q) ∨
      (∃ q, p.symm (nb d j) = Sum.inr q) := by
    rcases p.symm (nb d j) with q | q
    · exact Or.inl ⟨q,rfl⟩
    · exact Or.inr ⟨q,rfl⟩
  rcases hh with ⟨q,hq⟩ | ⟨q,hq⟩
  · simp [hq]
  · simp [hq,Ne.symm hc]

theorem actualPartition_neighbour_node {P F L N G : Type*}
    (p : P ⊕ F ≃ L) (ca cb : G) (hc : ca ≠ cb)
    (na : P → ℂ) (nb' : F → ℂ) (hi : Injective na)
    (nb : P → N → L) (d : P) (j : N) (hnb : nb d j ≠ p (Sum.inl d)) :
    let target := fun l => (p.symm l).elim (fun _ => ca) (fun _ => cb)
    let nodes := fun l => (p.symm l).elim na nb'
    target (nb d j)=target (p (Sum.inl d)) → nodes (nb d j)≠nodes (p (Sum.inl d)) := by
  dsimp only
  cases h : p.symm (nb d j) with
  | inl q =>
    simp only [p.symm_apply_apply,Sum.elim_inl]
    intro _ hn
    have hq := hi hn
    apply hnb
    apply p.symm.injective
    simp [h,hq]
  | inr q => simp [Ne.symm hc]
end
end RectangularH3.FirstAxes.SixOne
