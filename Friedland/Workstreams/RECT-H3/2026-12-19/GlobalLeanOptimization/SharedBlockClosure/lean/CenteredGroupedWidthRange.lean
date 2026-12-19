import CenteredGroupedWidth

namespace RectangularH3.Centered.ResidueGridAudit

def widthScalars (a b : Nat) : Bool :=
  let L := a+b-2
  (List.range L).all (fun t => shapeScalarChecks a b (L+t))

def rangeDemands (a lo n : Nat) : List DemandBox :=
  (List.range n).flatMap (fun i => compressDemand (widthDemands a (lo+i)))

def checkGroupedRange (a lo n : Nat) : Bool :=
  (List.range n).all (fun i => widthScalars a (lo+i)) &&
    (compressDemand (rangeDemands a lo n)).all (demandAccepted (indexedReceipt receiptBins))

theorem grouped_width_of_range {a lo n b : Nat}
    (hr : checkGroupedRange a lo n=true) (hl : lo≤b) (hh : b<lo+n) :
    checkGroupedWidth a b=true := by
  unfold checkGroupedRange at hr
  simp only [Bool.and_eq_true] at hr
  have hm : b-lo∈List.range n := List.mem_range.mpr (by omega)
  have he : lo+(b-lo)=b := by omega
  have ha := List.all_eq_true.mp hr.1 _ hm
  rw [he] at ha
  unfold checkGroupedWidth
  simp only [Bool.and_eq_true]
  refine ⟨ha, List.all_eq_true.mpr ?_⟩
  intro q hq
  apply demandAccepted_of_grouped hr.2
  apply List.mem_flatMap.mpr
  refine ⟨b-lo,hm,?_⟩
  rwa [he]

theorem grouped_mass_of_range {a lo n b c : Nat}
    (hr : checkGroupedRange a lo n=true) (hl : lo≤b) (hh : b<lo+n)
    (hd : pairedShape a b c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor a b c).a)
    (hgs : (envelopeFor a b c).g∣s) :
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  grouped_width_mass a b c hd (grouped_width_of_range hr hl hh) s hs hgs

theorem all_grouped_widths_of_blocks (chunk : Nat) (hp : 0<chunk)
    (blocks : ∀ a i, 25≤a → a≤47 → chunk*i<3*a →
      checkGroupedRange a (a+chunk*i) chunk=true)
    (a b : Nat) (ha : 25≤a) (ha' : a≤47) (hab : a≤b) (hb : b<4*a) :
    checkGroupedWidth a b=true := by
  let i := (b-a)/chunk
  have hdiv : (b-a)%chunk + chunk*i=b-a := Nat.mod_add_div (b-a) chunk
  have hrem : (b-a)%chunk<chunk := Nat.mod_lt _ hp
  have hi : chunk*i<3*a := by omega
  have hr := blocks a i ha ha' hi
  exact grouped_width_of_range hr (by omega) (by omega)

theorem all_paired_mass_of_grouped_blocks (chunk : Nat) (hp : 0<chunk)
    (blocks : ∀ a i, 25≤a → a≤47 → chunk*i<3*a →
      checkGroupedRange a (a+chunk*i) chunk=true)
    (a b c : Nat) (hd : pairedShape a b c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor a b c).a)
    (hgs : (envelopeFor a b c).g∣s) :
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) := by
  have h := hd
  unfold pairedShape at h
  simp only [decide_eq_true_eq] at h
  exact grouped_width_mass a b c hd
    (all_grouped_widths_of_blocks chunk hp blocks a b
      h.1 h.2.1 h.2.2.1 h.2.2.2.1) s hs hgs

#print axioms grouped_width_of_range
#print axioms all_paired_mass_of_grouped_blocks
end RectangularH3.Centered.ResidueGridAudit
