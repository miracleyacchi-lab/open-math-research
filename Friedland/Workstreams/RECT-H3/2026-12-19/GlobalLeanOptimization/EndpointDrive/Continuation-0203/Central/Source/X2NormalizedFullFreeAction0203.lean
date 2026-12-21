import X2ActualNormalizedReceiver0203
import X2ActualFullFreeOrbit0134
import Mathlib.Data.Finset.Sigma

namespace RectangularH3.X2

open RectangularH3.X1

variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}

def packBasicSelections0203 [Fintype G] (s : ∀ u,Finset (B u)) : Finset (rawBasic0134 (B:=B)) :=
  Finset.univ.sigma s

theorem pack_basic_relabel0203 [Fintype G] (s t : ∀ u,Finset (B u))
    (π : ∀ u,Equiv.Perm (B u)) (hπ : ∀ u,(s u).map (π u).toEmbedding=t u) :
    (packBasicSelections0203 s).map (Equiv.sigmaCongrRight π).toEmbedding =
      packBasicSelections0203 t := by
  ext l
  rcases l with ⟨u,l⟩
  rw [Finset.mem_map_equiv]
  unfold packBasicSelections0203
  simp only [Finset.mem_sigma,Finset.mem_univ,true_and]
  change (π u).symm l ∈ s u ↔ l ∈ t u
  rw [← hπ u, Finset.mem_map_equiv]

variable [∀ u,Fintype (B u)] [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)]
variable [∀ u,Fintype (W u)] [∀ u,Fintype (WP u)] [∀ u,Fintype (WC u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]

/-- Whole free-third matrix on the exact top-pivot-normalized raw row.
None of these added blocks freezes the particular stored z. -/
noncomputable def normalizedFullFree0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (h : NativePivotGuard0203 A g prev SY SZ)
    (s : Finset (rawBasic0134 (B:=B))) :=
  let R := normalizedPhysicalRow0203 A g prev SY SZ h
  augmentedFreeThird0134 (R.core i j) R.freeBasicY s

/-- Compute the physical normalized quotients after moving native labels;
the entire H0 plus the selected whole-free-third profile has the exact
same rank. The same raw action also furnishes its physical pivot guard. -/
theorem normalized_full_free_rank_orbit0203
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (h : NativePivotGuard0203 A g prev SY SZ)
    (π : ∀ u, Equiv.Perm (B u)) (s : Finset (rawBasic0134 (B:=B))) :
    (normalizedFullFree0203 (A.relabel π) g prev i j SY SZ
      (native_pivot_guard_action0203 A g prev SY SZ π h)
      (s.map (Equiv.sigmaCongrRight π).toEmbedding)).rank =
      (normalizedFullFree0203 A g prev i j SY SZ h s).rank := by
  unfold normalizedFullFree0203
  rw [normalized_physical_row_orbit0203]
  exact augmented_full_free_rank_orbit0134 _ i j s π

/-- Genuine rank transfer between selections of the same counts, on the
physical normalized receiver record, by a single allowed basic-label action.
It says nothing about a spurious maximum at points where the pivot is zero. -/
theorem normalized_full_free_same_counts0203 [Fintype G]
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g prev i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g prev J₀ J)
    (h : NativePivotGuard0203 A g prev SY SZ)
    (s t : ∀u, Finset (B u)) (hc : ∀ u,(s u).card=(t u).card) :
    ∃ π : ∀ u, Equiv.Perm (B u),
      (normalizedFullFree0203 (A.relabel π) g prev i j SY SZ
        (native_pivot_guard_action0203 A g prev SY SZ π h)
        (packBasicSelections0203 t)).rank =
        (normalizedFullFree0203 A g prev i j SY SZ h (packBasicSelections0203 s)).rank := by
  obtain ⟨π,hπ⟩ := original_group_label_permutations_0113 s t hc
  refine ⟨π,?_⟩
  rw [← pack_basic_relabel0203 s t π hπ]
  exact normalized_full_free_rank_orbit0203 A g prev i j SY SZ h π _

#print axioms pack_basic_relabel0203
#print axioms normalized_full_free_rank_orbit0203
#print axioms normalized_full_free_same_counts0203

end RectangularH3.X2
