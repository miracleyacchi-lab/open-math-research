import P36ScopeSmallDeficitFacts0812
import SmallDeficitInteriorThin0812
namespace RectangularH3.Backwards107

theorem p36_small_deficit_interior0812 {a b c : ℕ} (hs : Strict a b c)
    (hp : scopeAfterSeven77170711 a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hd : deficit a b c≤3*b) : DirectSmallDeficitInterior0812 a b c := by
  obtain ⟨hm,hsp,hf,hb⟩ := p36_scope_small_deficit_ancestor_facts0812 hp
  exact small_deficit_interior_of_ancestor_facts0812 hs htop hd hm hsp hf hb

#print axioms p36_small_deficit_interior0812
end RectangularH3.Backwards107
