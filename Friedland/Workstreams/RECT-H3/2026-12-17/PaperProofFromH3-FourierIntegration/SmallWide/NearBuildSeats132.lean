import NearTicketCounts132
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Materialize an explicit indexed receiving plan from the scalar
NEAR12 load guard, then identify each true ticket load with the
permutation trace. No separate load oracle or target ranking needed. -/
namespace RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near131 Finset
open scoped BigOperators
noncomputable section

theorem pad_mass {m e : ℕ} (base : Fin m ↪ Fin e) (w : Fin m → ℕ) :
    (∑ h, padPacket base w h) = ∑ i, w i := by
  classical
  let s := Finset.univ.map base
  have he : (∑ h ∈ s, padPacket base w h) = ∑ h, padPacket base w h := by
    refine Finset.sum_subset (Finset.subset_univ _) fun h _ hn => ?_
    have hm : h ∉ Set.range base := fun ⟨i,hi⟩ => hn (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
    exact Function.extend_apply' _ _ _ hm
  rw [← he,show s = Finset.univ.map base from rfl,Finset.sum_map]
  exact Finset.sum_congr rfl (fun i _ => base.injective.extend_apply _ _ _)

theorem pad_bound {m e H : ℕ} (base : Fin m ↪ Fin e) (w : Fin m → ℕ)
    (hw : ∀ i, w i ≤ H) (j : Fin e) : padPacket base w j ≤ H := by
  classical
  by_cases hj : j ∈ Set.range base
  · obtain ⟨i,rfl⟩ := hj
    rw [padPacket,base.injective.extend_apply]
    exact hw _
  · rw [padPacket,Function.extend_apply' _ _ _ hj]
    exact Nat.zero_le _

theorem build_receiver_seats {n r e K H : ℕ} (len : Fin n → ℕ)
    (label : (Σ p, Fin (len p)) ↪ Fin r)
    (middle : ∀ p, Fin (len p) → Finset (Fin (len p)))
    (room : ∀ p, len p ≤ e)
    (wmax : ∀ p v, (middle p v).card ≤ H)
    (budget : (∑ p, ∑ v, (middle p v).card) + e*H ≤ e*K) :
    ∃ L : Layout (Fin n) len r e,
      L.label = label ∧ L.middle = middle ∧ (∀ h, L.load h ≤ K) := by
  classical
  let base (p : Fin n) := Fin.castLEEmb (room p)
  let padded (p : Fin n) := padPacket (base p) (fun v => (middle p v).card)
  let packets := List.ofFn padded
  have hh : ∀ p ∈ packets, ∀ i, p i ≤ H := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact pad_bound (base i) _ (wmax i)
  have hbudget : (packets.map (fun w => ∑ i, w i)).sum + e*H ≤ e*K := by
    simp only [packets,List.map_ofFn,List.sum_ofFn,Function.comp_apply,padded,pad_mass]
    exact budget
  obtain ⟨plan,hmap,hplan⟩ := aggregate_capacity_for_placement packets hh hbudget
  have hlen : plan.length = n := by
    simpa only [List.length_map,packets,List.length_ofFn] using congrArg List.length hmap
  let entry (i : Fin n) := plan[i.val]'(by rw [hlen]; exact i.isLt)
  have hentry : List.ofFn entry = plan := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hn
    simp [entry]
  have hweight : (fun i : Fin n => (entry i).1) = padded := by
    apply List.ofFn_injective
    rw [← Function.comp_def,← List.map_ofFn,hentry,hmap]
  let dir (i : Fin n) := (entry i).2
  let L : Layout (Fin n) len r e := ⟨label,fun p => (base p).trans (dir p).toEmbedding,middle⟩
  refine ⟨L,rfl,rfl,?_⟩
  intro h
  have hform := load_of_permuted_packets L base dir (fun _ _ => rfl) h
  have hc := hplan h
  rw [← hentry,List.map_ofFn,List.sum_ofFn] at hc
  simp only [Function.comp_apply] at hc
  rw [hform]
  change (∑ p, padded p ((dir p).symm h)) ≤ K
  rw [← hweight]
  exact hc

#print axioms pad_mass
#print axioms build_receiver_seats
end
end RectangularH3.SmallWide.Near132
