import PartAxisMono2039
#check (FACombo.partMonoAxes2039 :
  ∀ {a b a' b' r n k : Nat}, a' ≤ a → b' ≤ b →
    FACombo.Part a b r n k → FACombo.Part a' b' r n k)
#check (FACombo.partDominatesAxes2039 :
  ∀ {a b a' b' r r' q q' k k' : Nat}, a' ≤ a → b' ≤ b →
    r ≤ r' → q' ≤ q → k ≤ k' → q'+k' ≤ r' →
    FACombo.Part a b r (q+k) k → FACombo.Part a' b' r' (q'+k') k')
#print axioms FACombo.partMonoAxes2039
#print axioms FACombo.partDominatesAxes2039
