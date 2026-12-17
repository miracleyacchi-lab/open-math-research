import NearBuildSeats132
import Mathlib.Data.Fintype.EquivFin

/-! Packet enumeration merely orders load balancing. Layout and labels
are returned in their original dependent finite index, not copied. -/
namespace RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near131 Finset
open scoped BigOperators
noncomputable section

theorem build_finite_receiver_seats {P : Type*} [Fintype P] {r e K H : ℕ} (len : P → ℕ)
    (label : (Σ p, Fin (len p)) ↪ Fin r)
    (middle : ∀ p, Fin (len p) → Finset (Fin (len p)))
    (room : ∀ p, len p ≤ e)
    (wmax : ∀ p v, (middle p v).card ≤ H)
    (budget : (∑ p, ∑ v, (middle p v).card) + e*H ≤ e*K) :
    ∃ L : Layout P len r e,
      L.label = label ∧ L.middle = middle ∧ (∀ h, L.load h ≤ K) := by
  classical
  let base (p : P) := Fin.castLEEmb (room p)
  let padded (p : P) := padPacket (base p) (fun v => (middle p v).card)
  let f := Fintype.equivFin P
  let n := Fintype.card P
  let packets := List.ofFn (padded ∘ f.symm)
  have hh : ∀ p ∈ packets, ∀ i, p i ≤ H := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact pad_bound (base (f.symm i)) _ (wmax (f.symm i))
  have hbudget : (packets.map (fun w => ∑ i, w i)).sum + e*H ≤ e*K := by
    simp only [packets,List.map_ofFn,List.sum_ofFn,Function.comp_apply,padded,pad_mass]
    rw [f.symm.sum_comp (fun p => ∑ v, (middle p v).card)]
    exact budget
  obtain ⟨plan,hmap,hplan⟩ := aggregate_capacity_for_placement packets hh hbudget
  have hlen : plan.length = n := by
    simpa only [List.length_map,packets,List.length_ofFn] using congrArg List.length hmap
  let entry (i : Fin n) := plan[i.val]'(by rw [hlen]; exact i.isLt)
  have hentry : List.ofFn entry = plan := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi hn
    simp [entry]
  have hweight : (fun i : Fin n => (entry i).1) = padded ∘ f.symm := by
    apply List.ofFn_injective
    rw [← Function.comp_def,← List.map_ofFn,hentry,hmap]
  let dir (p : P) := (entry (f p)).2
  let L : Layout P len r e := ⟨label,fun p => (base p).trans (dir p).toEmbedding,middle⟩
  refine ⟨L,rfl,rfl,?_⟩
  intro h
  have hform := load_of_permuted_packets L base dir (fun _ _ => rfl) h
  have hc := hplan h
  rw [← hentry,List.map_ofFn,List.sum_ofFn] at hc
  simp only [Function.comp_apply] at hc
  rw [hform]
  change (∑ p, padded p ((dir p).symm h)) ≤ K
  have he (p : P) : padded p = (entry (f p)).1 := by
    simpa using congrFun hweight (f p) |>.symm
  simp_rw [he]
  exact (f.sum_comp (fun p => (entry p).1 ((entry p).2.symm h))).trans_le hc

#print axioms build_finite_receiver_seats
end
end RectangularH3.SmallWide.Near132
