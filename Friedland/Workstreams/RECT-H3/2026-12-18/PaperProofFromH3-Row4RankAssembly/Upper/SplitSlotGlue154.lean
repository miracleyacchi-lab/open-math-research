import SplitAssemble154

/-! Bridge from the checked per-seat rank format to the full projected
receiver span consumed by the top paired assembly. -/
namespace RectangularH3.SmallWide.Split154
open RectangularH3.Packet RectangularH3.Packet.Star Matrix
open RectangularH3.SmallWide.Split153 RectangularH3.EarlyTransport46 Centered.AmbientCharge
noncomputable section

variable {a b c k e r : ℕ}

theorem full_projection_of_slots {n : Fin e → ℕ}
    (F : Matrix (Fin b) (Fin k) ℂ) (G : Matrix (Fin c) (Fin e) ℂ)
    (Y : ∀ i, Matrix (Fin (n i)) (Fin b) ℂ)
    (Z : ∀ i, Matrix (Fin (n i)) (Fin c) ℂ)
    (hslot : ∀ i j, vecMul (Z i j) G=axis i)
    (hmid : ∀ i,Function.Surjective (fun u => vecMul u (Y i*F))) :
    Submodule.span ℂ (Set.range (fun ij : (Σ i, Fin (n i)) =>
      pair (vecMul (Y ij.1 ij.2) F) (vecMul (Z ij.1 ij.2) G)))=⊤ := by
  let S := Submodule.span ℂ (Set.range (fun ij : (Σ i, Fin (n i)) =>
    pair (vecMul (Y ij.1 ij.2) F) (vecMul (Z ij.1 ij.2) G)))
  have hs (i : Fin e) (v : Coords k) : pair v (axis i) ∈ S := by
    obtain ⟨u,hu⟩ := hmid i v
    change vecMul u (Y i*F)=v at hu
    rw [← hu,expand_rows (Y i*F) u]
    change pairL (axis i) (∑ j, u j • (Y i*F) j) ∈ S
    rw [map_sum]
    simp only [map_smul]
    apply S.sum_mem
    intro j _
    apply S.smul_mem
    change pair (vecMul (Y i j) F) (axis i) ∈ S
    rw [← hslot i j]
    exact Submodule.subset_span ⟨⟨i,j⟩,rfl⟩
  apply top_unique
  intro A _
  have he : (∑ i : Fin e, pair (fun j => A (j,i)) (axis i))=A := by
    funext p
    simp [Finset.sum_apply,pair,axis,mul_ite]
  rw [← he]
  exact S.sum_mem fun i _ => hs i _

variable {M : Fin a → ℕ}

/-- The usual paired certificate interface: receiver slots are at
literal axes after projection, each slot's middle rows span, and
every row has been obtained in the same actual limiting space. -/
theorem grid_of_split_cyclic_slots
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (D : SplitAddress a r) (y : ListOf r b) (z : ListOf r c)
    (F : ∀ g, Matrix (Fin b) (Fin (b-M g)) ℂ)
    (G : ∀ g, Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) ℂ)
    (hF : ∀ g, QuotientSplit (labelRows y (cyclicPivotLabel97 roster g)) (F g))
    (hG : ∀ g, QuotientSplit (labelRows z (cyclicThirdLabel97 roster next g)) (G g))
    (honto : ∀ g, Function.Surjective (fun B : Fin (M (next.symm g)) → ℂ =>
      vecMul B (labelRows y (cyclicPivotLabel97 roster (next.symm g)) * F g)))
    (n : ∀ g, Fin (c-(M g+M (next.symm g))) → ℕ)
    (Y : ∀ g i, Matrix (Fin (n g i)) (Fin b) ℂ)
    (Z : ∀ g i, Matrix (Fin (n g i)) (Fin c) ℂ)
    (hslot : ∀ g i j, vecMul (Z g i j) (G g)=axis i)
    (hmid : ∀ g i, Function.Surjective (fun u => vecMul u (Y g i*F g)))
    (hrow : ∀ g i j, box (axis g) (Y g i j) (Z g i j) ∈
      splitActual (cyclicPivotFirst97 roster) y z (cyclicPivotFull97 roster next) D.center D.slope D.velocity) :
    GridSpan a b c r :=
  grid_of_split_cyclic_projection roster next D y z F G hF hG honto
    (fun g => Σ i, Fin (n g i)) (fun g ij => Y g ij.1 ij.2) (fun g ij => Z g ij.1 ij.2)
    (fun g ij => hrow g ij.1 ij.2) (fun g => full_projection_of_slots
      (F g) (G g) (Y g) (Z g) (hslot g) (hmid g))

#print axioms full_projection_of_slots
#print axioms grid_of_split_cyclic_slots
end
end RectangularH3.SmallWide.Split154
