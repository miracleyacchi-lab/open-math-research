import Wave16ShortBands
import ShortSeed9_10_12FinalCached
import ShortSeed9_10_14FinalCached
import ShortSeed9_10_15FinalCached
import ShortSeed9_10_16FinalCached
import ShortSeed9_11_12FinalCached
import ShortSeed9_12_13FinalCached
import ShortSeed9_12_14FinalCached
import ShortSeed9_15_16FinalCached
import ShortSeed9_15_17FinalCached

namespace RectangularH3.SubmissionWave17
open SubmissionWave15 SubmissionWave16

def checked9 : List (ℕ × ℕ) := [(10,2),(10,4),(10,5),(10,6),(11,1),(12,1),(12,2),(15,1),(15,2)]
def outstanding9 : List (ℕ × ℕ) := (residual9.drop 4).filter (fun j => decide (j∉checked9))

theorem checked9_grid : SeedList 9 checked9 := by
  intro b u h
  simp only [checked9,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact QuotientBinary.seed_9_10_12
  · exact QuotientBinary.seed_9_10_14
  · exact QuotientBinary.seed_9_10_15
  · exact QuotientBinary.seed_9_10_16
  · exact QuotientBinary.seed_9_11_12
  · exact QuotientBinary.seed_9_12_13
  · exact QuotientBinary.seed_9_12_14
  · exact QuotientBinary.seed_9_15_16
  · exact QuotientBinary.seed_9_15_17

theorem nine_seed_fill (hs : SeedList 9 outstanding9) : SeedList 9 (residual9.drop 4) := by
  intro b u h
  by_cases hk : (b,u)∈checked9
  · exact checked9_grid b u hk
  · exact hs b u (List.mem_filter.mpr ⟨h,by simpa only [decide_eq_true_eq] using hk⟩)

theorem short9_from_outstanding {b c : ℕ} (hS : Strict 9 b c) (hc : c≤L 9 b)
    (h : SeedList 9 outstanding9) : GridSpan 9 b c (expected 9 b c) :=
  short9_noBase hS hc (fun v _ _ hm => nine_seed_fill h v _ hm)

theorem short9_through_15 {b c : ℕ} (hS : Strict 9 b c) (hb : b≤15) (hc : c≤L 9 b) :
    GridSpan 9 b c (expected 9 b c) := by
  apply short9_noBase hS hc
  intro v hv _ hm
  by_cases hk : (v,c-b)∈checked9
  · exact checked9_grid v _ hk
  have hmem : (v,c-b)∈outstanding9 := List.mem_filter.mpr ⟨hm,by simpa only [decide_eq_true_eq] using hk⟩
  have hAll : outstanding9.all (fun j => decide (15<j.1))=true := by decide +kernel
  have hlt := of_decide_eq_true (List.all_eq_true.mp hAll _ hmem)
  omega

theorem outstanding9_count : outstanding9.length=13 := by decide +kernel
#print axioms checked9_grid
#print axioms short9_from_outstanding
#print axioms short9_through_15
#print axioms outstanding9_count
theorem nine_keys_equiv :
    SeedList 9 (residual9.drop 4) ↔ SeedList 9 outstanding9 :=
  ⟨fun h b u hm => h b u (List.mem_filter.mp hm).1,nine_seed_fill⟩

#print axioms nine_keys_equiv
end RectangularH3.SubmissionWave17
