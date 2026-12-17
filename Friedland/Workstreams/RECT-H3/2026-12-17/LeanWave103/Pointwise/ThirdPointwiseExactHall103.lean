import ThirdPointwiseMaskSound102
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.ThirdGap.Pointwise
open scoped BigOperators

def senderIndices (u : Cert) (j : Nat) : List Nat :=
  (List.range u.a).filter (fun i => D u i == j)

theorem mem_senderIndices {u : Cert} {j i : Nat} :
    i ∈ senderIndices u j ↔ i<u.a ∧ D u i=j := by
  simp [senderIndices]

theorem senders_eq (u : Cert) (j : Nat) :
    senders u j=(senderIndices u j).map (M u) := by
  simp only [senders,ClassRows,rows,senderIndices,List.filter_map,List.map_map,Function.comp_def]

theorem senderIndices_nodup (u : Cert) (j : Nat) :
    (senderIndices u j).Nodup :=
  List.nodup_range.filter _

noncomputable def classEnumeration (u : Cert) (j : Nat) :
    Fin (senderIndices u j).length ≃ {i : Fin u.a // D u i.val=j} := by
  let idx := senderIndices u j
  let f : Fin idx.length → {i : Fin u.a // D u i.val=j} := fun k =>
    let h := mem_senderIndices.mp (List.get_mem (l:=idx) k)
    ⟨⟨idx.get k,h.1⟩,h.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro k l h
    exact (senderIndices_nodup u j).get_inj_iff.mp (congrArg (fun x => x.val.val) h)
  · intro x
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (mem_senderIndices.mpr ⟨x.val.isLt,x.property⟩)
    exact ⟨k,Subtype.ext (Fin.ext hk)⟩

def receiverZ (u : Cert) (i : Nat) : Nat :=
  X u i+(i+1)*slack u/u.a-i*slack u/u.a
def receiverQ₂ (u : Cert) (i : Nat) : Nat :=
  receiverZ u i*(senders u 2).sum/total u+bit u i
def receiverQ (u : Cert) (j i : Nat) : Nat :=
  if j=1 then receiverZ u i-2*receiverQ₂ u i else receiverQ₂ u i

theorem targets_eq (u : Cert) (j : Nat) :
    targets u j = (List.range u.a).map (receiverQ u j) := by
  simp only [targets,targetRows,rows,List.map_map,Function.comp_def]
  rfl

private theorem sum_list_index (L : List Nat) : (∑ i : Fin L.length, L.get i) = L.sum := by
  rw [← List.sum_ofFn, List.ofFn_get]

private theorem sum_range_map (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum=(∑ i : Fin n, f i.val) := by
  have h : List.ofFn (fun i : Fin n => f i.val) = (List.range n).map f := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [← h,List.sum_ofFn]

private theorem le_foldl_max (L : List Nat) (init n : Nat) (h : n ∈ L) :
    n ≤ L.foldl max init := by
  induction L generalizing init with
  | nil => simp at h
  | cons t ts IH =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with (rfl|h)
    · have hb (xs : List Nat) (z : Nat) : z ≤ xs.foldl max z := by
        induction xs generalizing z with
        | nil => rfl
        | cons v vs ih => exact (le_max_left z v).trans (ih (max z v))
      exact (le_max_right init n).trans (hb ts _)
    · exact IH (max init t) h

/-- Exact finite-type inputs of transport inequality (1), one real sender
index per member of the original degree class. -/
theorem checked_hall_class103 {u : Cert} (h : PointwiseFacts u) (j : Nat) (hj : j=1 ∨ j=2) :
    let n := (senderIndices u j).length
    let cls := classEnumeration u j
    let S (i : Fin n) := M u (cls i).val.val
    let Q (g : Fin u.a) := receiverQ u j g.val
    let sm := (senders u j).foldl max 0
    let qm := (targets u j).foldl max 0
    4 ≤ n ∧ n ≤ u.a ∧ (∀ i, S i ≤ sm) ∧ (∀ g, Q g ≤ qm) ∧
    (∑ i, S i) = (∑ g, Q g) ∧
    (∀ i, ((u.a-1)/n+2)*(2*j+1) ≤ S i) ∧
    (∀ g, 2*(2*j+1) ≤ Q g) ∧
    (u.a+n-1)*(2*j+1)+(sm+2*qm) ≤ (∑ g, Q g) ∧
    (u.a+n-1)*(2*j+1)+(2*sm+qm) ≤ (∑ g, Q g) := by
  have hh : ClassFacts u.a j (senders u j) (targets u j) := by
    rcases hj with rfl|rfl
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  let n := (senderIndices u j).length
  let cls := classEnumeration u j
  let S (i : Fin n) := M u (cls i).val.val
  let Q (g : Fin u.a) := receiverQ u j g.val
  have hlen : (senders u j).length=(senderIndices u j).length := by simp [senders_eq]
  have hS (i : Fin n) : S i ∈ senders u j := by
    rw [senders_eq]
    exact List.mem_map.mpr ⟨_,List.get_mem (l:=senderIndices u j) i,rfl⟩
  have hQ (g : Fin u.a) : Q g ∈ targets u j := by
    rw [targets_eq]
    exact List.mem_map.mpr ⟨g.val,List.mem_range.mpr g.isLt,rfl⟩
  have hSt : (∑ i, S i)=(senders u j).sum := by
    rw [senders_eq]
    change (∑ i : Fin (senderIndices u j).length, M u ((senderIndices u j).get i)) = _
    rw [← List.sum_ofFn]
    change (List.ofFn (M u ∘ (senderIndices u j).get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hQt : (∑ g, Q g)=(targets u j).sum :=
    ((targets_eq u j).symm ▸ sum_range_map u.a (receiverQ u j)).symm
  dsimp only [ClassFacts] at hh
  obtain ⟨⟨ha,hna,hab,h₁,h₂⟩,hminS,hminQ⟩ := hh
  dsimp only
  refine ⟨by simpa only [hlen] using ha,by simpa only [hlen] using hna,fun i => le_foldl_max _ _ _ (hS i),
    fun g => le_foldl_max _ _ _ (hQ g),hSt.trans (hab.trans hQt.symm),
    fun i => ?_,fun g => hminQ _ (hQ g),?_,?_⟩
  · have h := hminS _ (hS i)
    rw [hlen] at h
    exact h
  · rw [hQt]
    simpa only [hlen,Nat.mul_comm (2*j+1)] using h₁
  · rw [hQt]
    simpa only [hlen,Nat.mul_comm (2*j+1)] using h₂

#print axioms classEnumeration
#print axioms checked_hall_class103
end RectangularH3.ThirdGap.Pointwise
