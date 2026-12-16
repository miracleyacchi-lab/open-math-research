import SteinerComplete26
import BinaryExpandedGate22
import SteinerMixedGate24

namespace RectangularH3.ShortPencil.Steiner

theorem all_steiner_of_tri_gate {a b c r : ℕ} (h : Tri.Gate a b c r) :
    AllSteinerGate a b c r := by
  obtain ⟨ha,hb,_,_,hc,hm,hcost⟩ := h
  have hn : catalogSlices c=c/3 := by unfold catalogSlices; omega
  exact all_steiner_gate_iff.mpr ⟨7,⟨by decide,Or.inl (by decide)⟩,ha,hb,by rwa [hn],hcost⟩

theorem all_steiner_of_tri {a b c : ℕ} (h : Tri.Certified a b c) : AllSteinerCertified a b c := by
  rcases h with h|h|h
  · exact .inl (all_steiner_of_tri_gate h)
  · exact .inr (.inl (all_steiner_of_tri_gate h))
  · exact .inr (.inr (all_steiner_of_tri_gate h))

theorem all_steiner_of_binary_gate {a b c r : ℕ} (h : ExpandedBinaryGate a b c r) :
    AllSteinerGate a b c r := by
  obtain ⟨hc,hc3,h7,hcost⟩ := h
  let cap := sliceCap a b c r
  let e := binaryExponent cap
  let t := binaryHead cap
  let k := (e-3)/2
  obtain ⟨he,heodd⟩ := binary_exponent_valid h7
  have hT : t=2^(2*k+3)-1 := by
    change 2^e-1=2^(2*k+3)-1
    change 3≤e at he
    change e%2=1 at heodd
    rw [show e=2*k+3 by dsimp [k]; omega]
  have hsT : 3*binaryS k+1=t := (binary_order k).trans hT.symm
  obtain ⟨ha,hb,hm⟩ := cap_spec (a:=a) (b:=b) (c:=c) (r:=r)
    (t:=t) (by omega) (binary_head_le_cap cap)
  have ht : 3≤t := by have := binaryS_pos k; omega
  obtain ⟨m,hD⟩ : ∃ m, Nonempty (Design t m) := by rw [←hsT]; exact ⟨_,⟨projectiveDesign k⟩⟩
  change 3*(a*b)+expandedCharge a b t≤3*r+t*L a b at hcost
  have hn : catalogSlices c=c/3 := by unfold catalogSlices; omega
  exact all_steiner_gate_complete.mpr ⟨t,m,ht,hD,ha,hb,by rwa [hn],(Nat.le_add_right _ _).trans hcost⟩

theorem all_steiner_of_binary {a b c : ℕ} (h : ExpandedBinaryCertified a b c) : AllSteinerCertified a b c := by
  rcases h with h|h|h
  · exact .inl (all_steiner_of_binary_gate h)
  · exact .inr (.inl (all_steiner_of_binary_gate h))
  · exact .inr (.inr (all_steiner_of_binary_gate h))

theorem all_steiner_of_fano_gate {a b c r : ℕ} (h : FanoGate a b c r) :
    AllSteinerGate a b c r := by
  obtain ⟨hc,k,hg⟩ := fano_gate_optimal.mp h
  have hc' : CatalogOrientation [sevenS k] a b c r :=
    List.any_eq_true.mpr ⟨sevenS k,by simp,decide_eq_true hg⟩
  have hs : CatalogSound [sevenS k] := by simpa using seven_catalog_sound [k]
  exact all_steiner_of_skolem (skolem_of_catalog hs hc')

theorem all_steiner_of_fano {a b c : ℕ} (h : FanoCertified a b c) : AllSteinerCertified a b c := by
  rcases h with h|h|h
  · exact .inl (all_steiner_of_fano_gate h)
  · exact .inr (.inl (all_steiner_of_fano_gate h))
  · exact .inr (.inr (all_steiner_of_fano_gate h))

theorem all_steiner_of_mixed_gate {a b c r : ℕ} (h : MixedGate a b c r) :
    AllSteinerGate a b c r :=
  all_steiner_of_skolem (skolem_of_catalog (mixed_choices_sound _) h.2)

theorem all_steiner_of_mixed {a b c : ℕ} (h : MixedCertified a b c) : AllSteinerCertified a b c := by
  rcases h with h|h|h
  · exact .inl (all_steiner_of_mixed_gate h)
  · exact .inr (.inl (all_steiner_of_mixed_gate h))
  · exact .inr (.inr (all_steiner_of_mixed_gate h))

#print axioms all_steiner_of_tri
#print axioms all_steiner_of_binary
#print axioms all_steiner_of_fano
#print axioms all_steiner_of_mixed
end RectangularH3.ShortPencil.Steiner
