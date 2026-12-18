import SplitUnitThirdRuns165

namespace RectangularH3.SmallWide.Split168
open RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split165
open Matrix
noncomputable section

/-- An ordered compressed third-ticket list. Receiver, number of units
seats, and rows per seat can vary without changing the verifier. -/
structure ThirdSeatRuns (g : Fin 15) (n k : ℕ) where
  seat : Fin n → Fin (width g)
  runs : Fin n → List ThirdRun

variable {g : Fin 15} {n k : ℕ}

/-- Numerical form of belonging to neither cyclic head owner. -/
def outsideNumber (g : Fin 15) (x : ℕ) : Prop :=
  x<593 ∧ (x<p g ∨ p g+m g≤x) ∧
    (x<p (next.symm g) ∨ p (next.symm g)+m (next.symm g)≤x)

instance (g : Fin 15) (x : ℕ) : Decidable (outsideNumber g x) := by
  unfold outsideNumber
  infer_instance

def readSeatNumber (g : Fin 15) (x : ℕ) : ℕ :=
  (thirdBlocks g)[x/16]! / 64^(x%16) % 64 % width g

def ThirdSeatRuns.labels (D : ThirdSeatRuns g n k) (s : Fin n) : List ℕ :=
  (D.runs s).flatMap ThirdRun.expand

def rawAssignmentOK (g : Fin 15) (seat x : ℕ) : Bool :=
  decide (outsideNumber g x) && (readSeatNumber g x == seat)

def thirdRunOK (g : Fin 15) (seat : ℕ) (r : ThirdRun) : Bool :=
  if r.forward then (List.range r.count).all (fun i => rawAssignmentOK g seat (r.raw i))
  else rawAssignmentOK g seat r.first

def ThirdSeatRuns.check (D : ThirdSeatRuns g n k) (s : Fin n) : Bool :=
  ((D.labels s).length == k) && (D.runs s).all (thirdRunOK g (D.seat s).val)

private theorem thirdRunOK_sound {seat x : ℕ} {r : ThirdRun}
    (h : thirdRunOK g seat r=true) (hx : x∈r.expand) :
    rawAssignmentOK g seat x=true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  unfold thirdRunOK at h
  by_cases hf : r.forward
  · have h' : (List.range r.count).all (fun j => rawAssignmentOK g seat (r.raw j))=true := by
      simpa only [if_pos hf] using h
    exact List.all_eq_true.mp h' i hi
  · simpa [ThirdRun.raw,hf] using h

theorem ThirdSeatRuns.length_of_check (D : ThirdSeatRuns g n k) (s : Fin n)
    (hs : D.check s=true) : (D.labels s).length=k := by
  have h := (Bool.and_eq_true_iff.mp hs).1
  simpa only [Nat.beq_eq_true_eq] using h

theorem ThirdSeatRuns.raw_of_check (D : ThirdSeatRuns g n k) (s : Fin n)
    (hs : D.check s=true) (x : ℕ) (hx : x∈D.labels s) :
    outsideNumber g x ∧ readSeatNumber g x=(D.seat s).val := by
  obtain ⟨r,hr,hmem⟩ := List.mem_flatMap.mp hx
  have h := thirdRunOK_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 r hr) hmem
  simpa only [rawAssignmentOK,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] using h

theorem outside_of_raw {g : Fin 15} {j : Fin 593} (h : outsideNumber g j.val) :
    (roster.symm j).1≠g ∧ (roster.symm j).1≠next.symm g := by
  let u := roster.symm j
  have hu : (roster u).val=j.val := congrArg Fin.val (roster.apply_symm_apply j)
  have he : p u.1+u.2.val=j.val := (roster_number u.1 u.2).symm.trans hu
  have hwidth := u.2.isLt
  have hfield (i : Fin 15) (hi : j.val<p i ∨ p i+m i≤j.val) : u.1≠i := by
    intro hh
    have hwidth' : u.2.val<m i := lt_of_lt_of_eq hwidth (congrArg m hh)
    have hp := congrArg p hh
    rw [hp] at he
    omega
  exact ⟨hfield g h.2.1,hfield (next.symm g) h.2.2⟩

def ThirdSeatRuns.mark (D : ThirdSeatRuns g n k) (h : ∀ s,D.check s=true)
    (s : Fin n) (j : Fin k) : Fin 593 :=
  let hj : j.val<(D.labels s).length := (D.length_of_check s (h s)).symm ▸ j.isLt
  let x := (D.labels s)[j.val]'hj
  ⟨x,(D.raw_of_check s (h s) x (List.getElem_mem hj)).1.1⟩

theorem ThirdSeatRuns.mark_facts (D : ThirdSeatRuns g n k) (h : ∀ s,D.check s=true)
    (s : Fin n) (j : Fin k) :
    outsideNumber g (D.mark h s j).val ∧ thirdAssigned g (D.mark h s j)=D.seat s := by
  let hj : j.val<(D.labels s).length := (D.length_of_check s (h s)).symm ▸ j.isLt
  let x := (D.labels s)[j.val]'hj
  have hx := D.raw_of_check s (h s) x (List.getElem_mem hj)
  exact ⟨hx.1,Fin.ext hx.2⟩

/-- Generic transport on the already fixed third chart; no middle or
rank check is folded into the compressed finite placement verifier. -/
theorem ThirdSeatRuns.factor_of_full (D : ThirdSeatRuns g n k) (h : ∀ s,D.check s=true)
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin (width g)) ℂ)
    (hfull : ∀ t : Exterior roster next g,vecMul (z t.val) G=axis (thirdAssigned g t.val))
    (s : Fin n) (j : Fin k) : vecMul (z (D.mark h s j)) G=axis (D.seat s) := by
  let t : Exterior roster next g := ⟨D.mark h s j,outside_of_raw (D.mark_facts h s j).1⟩
  exact (hfull t).trans (congrArg axis (D.mark_facts h s j).2)

#print axioms ThirdSeatRuns.mark_facts
#print axioms ThirdSeatRuns.factor_of_full
end
end RectangularH3.SmallWide.Split168

