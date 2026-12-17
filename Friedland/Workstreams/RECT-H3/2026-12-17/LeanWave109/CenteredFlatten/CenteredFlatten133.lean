import CenteredConstruct132
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! Compact input representation: one slot per raw evaluation, with
derivative count computed from the packet's assigned color. No list of
matrix minors or per-output proof certificates is needed. -/
namespace RectangularH3.Centered.Bank
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

structure SlotMap (B : Bank C g c) where
  slot : ∀ j : Fin B.depth, Fin (C.roster.n (B.idx j.succ)) → Option (Fin B.e)
  active : Fin B.depth → Bool
  only : ∀ j, active j = true → ∀ u v k, slot j u = some k → slot j v = some k → u = v

namespace SlotMap
variable (V : SlotMap B)

def visible (j : Fin B.depth) (k : Fin B.e) : List (Fin (C.roster.n (B.idx j.succ))) :=
  (List.finRange _).filter (fun x => decide (V.slot j x = some k))

def derivative (j : Fin B.depth) (v : Fin (C.roster.n (B.idx j.succ))) :
    List (Fin (C.diff (B.idx j.succ))) :=
  if V.active j then
    (List.finRange _).filter (fun o => decide ((C.packet (B.idx j.succ)).selectedColor v o = g))
  else []

def labelRows (j : Fin B.depth) (v : Fin (C.roster.n (B.idx j.succ))) : List (Row C (B.idx j.succ)) :=
  ⟨v,none⟩ :: (V.derivative j v).map (fun d => ⟨v,some d⟩)

def instructions : B.Instructions :=
  fun j k => (V.visible j k).flatMap (V.labelRows j)

theorem got_eval (j : Fin B.depth) (v : Fin (C.roster.n (B.idx j.succ)))
    (z : Row C (B.idx j.succ)) (h : z ∈ V.labelRows j v) : z.eval = v := by
  simp only [labelRows,List.mem_cons,List.mem_map] at h
  rcases h with h | ⟨u,_,rfl⟩
  · rw [h]
  rfl

theorem row_slot (j : Fin B.depth) (k : Fin B.e) (z : Row C (B.idx j.succ))
    (h : z ∈ V.instructions j k) : V.slot j z.eval = some k := by
  obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp h
  rw [V.got_eval j v z hu]
  exact of_decide_eq_true (List.mem_filter.mp hv).2

theorem row_derivative (j : Fin B.depth) (k : Fin B.e) (z : Row C (B.idx j.succ))
    (h : z ∈ V.instructions j k) (i : Fin (C.diff (B.idx j.succ)))
    (hi : z.derivative = some i) :
    V.active j = true ∧ (C.packet (B.idx j.succ)).selectedColor z.eval i = g := by
  obtain ⟨v,_,hu⟩ := List.mem_flatMap.mp h
  simp only [labelRows,List.mem_cons,List.mem_map] at hu
  rcases hu with heq | ⟨u,hu,rfl⟩
  · rw [heq] at hi; contradiction
  have e : u = i := Option.some.inj hi
  subst i
  unfold derivative at hu
  split at hu
  · exact ⟨by assumption,of_decide_eq_true (List.mem_filter.mp hu).2⟩
  simp at hu

theorem anchor_unique_one (j : Fin B.depth) (v : Fin (C.roster.n (B.idx j.succ))) :
    ((V.labelRows j v).map Row.anchor).Nodup := by
  let P := C.packet (B.idx j.succ)
  have hdd : (V.derivative j v).Nodup := by
    unfold derivative
    split
    · exact (List.nodup_finRange _).filter _
    exact List.nodup_nil
  rw [labelRows,List.map_cons,List.map_map]
  change (v :: (V.derivative j v).map (P.selected v)).Nodup
  rw [List.nodup_cons]
  refine ⟨?_,hdd.map (P.selected v).injective⟩
  intro h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  exact P.selected_ne v j eq

theorem valid (count : ∀ k, ∑ j, (V.instructions j k).length = B.k) :
    B.Valid V.instructions := by
  refine ⟨?_,?_,?_,?_,count⟩
  · intro j k
    unfold instructions
    rw [List.map_flatMap,List.nodup_flatMap]
    refine ⟨fun v _ => V.anchor_unique_one j v,?_⟩
    have hn := (List.nodup_finRange _).filter (fun x => decide (V.slot j x = some k))
    apply List.Pairwise.imp_of_mem (fun {v w} hv hw hne => ?_) hn
    have hv' : V.slot j v = some k := of_decide_eq_true (List.mem_filter.mp hv).2
    have hw' : V.slot j w = some k := of_decide_eq_true (List.mem_filter.mp hw).2
    cases ht : V.active j with
    | true => exact (hne (V.only j ht v w k hv' hw')).elim
    | false =>
      simp only [labelRows,derivative,ht,Bool.false_eq_true,if_false,List.map_nil,List.map_cons]
      intro z hz hw
      have he : v = w := (List.mem_singleton.mp hz).symm.trans (List.mem_singleton.mp hw)
      exact hne he
  · intro j k v hv w hw hsome
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hsome
    have hd := (V.row_derivative j k v hv i hi).1
    exact V.only j hd v.eval w.eval k (V.row_slot j k v hv) (V.row_slot j k w hw)
  · intro j k z hz i hi
    exact (V.row_derivative j k z hz i hi).2
  · intro j k k' z hz w hw he
    exact Option.some.inj ((V.row_slot j k z hz).symm.trans
      ((congrArg (V.slot j) he).trans (V.row_slot j k' w hw)))

#print axioms valid
end SlotMap
end
end RectangularH3.Centered.Bank
