import P36ExtraAncestorNegatives0812
namespace RectangularH3.Backwards107

/-- Eliminate the second excess on the named original P36, not a fresh
Scope. The original cumulative P38 theorem supplies the necessary Cap. -/
theorem p36_no_second_excess0812 {a b c : ℕ} (hs : Strict a b c)
    (hp : scopeAfterSeven77170711 a b c) : deficit a b c ≠ L a b+2 :=
  fun he => no_second_deficit_after_g29_and_d2_both_0203 hs hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 he

/-- Remaining low half of the first band after the actual high Case3a
cut: the only possible excesses in this half are below ten. -/
theorem p36_case3a_half_excess_bound0812 {a b c s : ℕ}
    (hp : scopeAfterSeven77170711 a b c) (ha : 13≤a)
    (he : deficit a b c = L a b+s) (hw : 2*(a-2+s)≤b) : s<10 := by
  by_contra! hn
  apply p36_no_sharedSpineCase3aHighHit0848_0812 hp
  refine ⟨ha,by omega,?_⟩
  unfold L at he
  omega

/-- In the narrow-normalized first band, use the same P36 HIGHER
non-hit to bound the quadratic excess without a finite width choice. -/
theorem p36_higher_sqrt_excess_bound0812 {a b c s : ℕ}
    (hp : scopeAfterSeven77170711 a b c) (hb : 350≤b)
    (he : deficit a b c = L a b+s) (h2 : 2*b<deficit a b c)
    (h4 : 4*s<L a b) : s^2≤L a b+2*s := by
  by_contra! hq
  apply p36_no_higherWideSqrtHit1828_0812 hp
  unfold higherWideSqrtHit1828
  have hsub : deficit a b c-L a b=s := by omega
  rw [hsub]
  exact ⟨hb,h2,by omega,hq⟩

#print axioms p36_no_second_excess0812
#print axioms p36_case3a_half_excess_bound0812
#print axioms p36_higher_sqrt_excess_bound0812
end RectangularH3.Backwards107
