import CenteredPairedDomain
namespace RectangularH3.Centered.ResidueGridAudit

/-- A block checks dimensions only. There are no receipt copies, donor
indices, or per-shape labels in the certificate. -/
def checkWidthRange (a b n : Nat) : Bool :=
  (List.range n).all (fun i => checkWidth a (b+i))

theorem width_of_range {a b n : Nat} (h : checkWidthRange a b n=true)
    {w : Nat} (lo : b≤w) (hi : w<b+n) : checkWidth a w=true := by
  have hm : w-b ∈ List.range n := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp h _ hm
  have he : b+(w-b)=w := by omega
  change checkWidth a (b+(w-b))=true at hh
  rwa [he] at hh

theorem paired_mass_of_width_range {a lo n b c : Nat}
    (hb : checkWidthRange a lo n=true) (hlo : lo≤b) (hhi : b<lo+n)
    (hd : pairedShape a b c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor a b c).a)
    (hgs : (envelopeFor a b c).g∣s) :
    let e := envelopeFor a b c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_shape_mass_of_check a b c hd
    (paired_check_of_width a b c hd (width_of_range hb hlo hhi)) s hs hgs

#print axioms paired_mass_of_width_range
end RectangularH3.Centered.ResidueGridAudit
