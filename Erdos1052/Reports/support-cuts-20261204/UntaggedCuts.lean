import Std

namespace Erdos1052.UntaggedCuts

def leftProduct : List (Int × Int) → Int
  | [] => 1
  | (u, _) :: tail => u * leftProduct tail

def rightProduct : List (Int × Int) → Int
  | [] => 1
  | (_, v) :: tail => v * rightProduct tail

/-- Take the entries of a selected cut in any order. -/
theorem product_difference (entries : List (Int × Int)) (modulus : Int)
    (localDivides : ∀ pair ∈ entries, modulus ∣ pair.2 - pair.1) :
    modulus ∣ rightProduct entries - leftProduct entries := by
  induction entries with
  | nil => simp [rightProduct, leftProduct]
  | cons pair rest ih =>
    obtain ⟨u,v⟩ := pair
    obtain ⟨s, hs⟩ := localDivides (u,v) (by simp)
    obtain ⟨t, ht⟩ := ih (fun p hp => localDivides p (by simp [hp]))
    change v-u = modulus*s at hs
    refine ⟨s * rightProduct rest + u*t, ?_⟩
    simp only [leftProduct,rightProduct]
    grind

/-- The products outside the cut have been absorbed into a,b. -/
theorem source_cut (a b sourceB sourceF : Int)
    (entries : List (Int × Int)) (modulus : Int)
    (localDivides : ∀ pair ∈ entries, modulus ∣ pair.2 - pair.1)
    (binary : sourceB=b*leftProduct entries)
    (five : sourceF=a*rightProduct entries) : modulus ∣ b*sourceF-a*sourceB := by
  obtain ⟨z,hz⟩ := product_difference entries modulus localDivides
  refine ⟨a*b*z, ?_⟩
  grind

#print axioms product_difference
#print axioms source_cut
end Erdos1052.UntaggedCuts
