import CoreFanHigherGramAlignment565
import CoreFanHigherPinnedParameters571
import CoreFanPhysicalCellTest387
import CoreFanFullStationaryAssembly362

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
noncomputable section

def higherOwnedCell574 {p s k B : ℕ} (mark : Fin k ↪ Fin p) :
    PhysicalMixedCell387 mark s B → HigherFirst432 p s × (Fin k ⊕ Fin B)
  | .inl u => ((higherScalarCell432 mark u).1,.inl (higherScalarCell432 mark u).2)
  | .inr (i,j) => (.inl (mark i),.inr j)

def higherCellOwner574 {p s k B : ℕ} {mark : Fin k ↪ Fin p} :
    PhysicalMixedCell387 mark s B → Fin k
  | .inl (.inl x) => x.2
  | .inl (.inr x) => x.val.2
  | .inr x => x.1

theorem higher_owned_cell_is_pair_direction574 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z)
    (cell : PhysicalMixedCell387 mark s (d+1)) :
    let m := literalMarkOf294 (higherGramExtension565 e₁ e₂ t z ∘ Sum.inl)
    let q := higherOwnedCell574 mark cell
    Pi.single (e₁.symm q.1,e₂.symm q.2) (1:ℂ) ∈
      range (literalPairMatrix362 m (sel (higherCellOwner574 cell))).mulVecLin := by
  classical
  dsimp only
  let m := literalMarkOf294 (higherGramExtension565 e₁ e₂ t z ∘ Sum.inl)
  let q := higherOwnedCell574 mark cell
  let i := higherCellOwner574 cell
  have hX (j : Fin a) : m.x (sel i) j=(if e₁ j=.inl (mark i) then 1 else 0) :=
    (higher_gram_extension_exact565 e₁ e₂ t z).1 (sel i) j |>.trans (hz.1 i (e₁ j))
  have hY (j : Fin b) : m.y (sel i) j=(if e₂ j=.inl i then 1 else 0) :=
    (higher_gram_extension_exact565 e₁ e₂ t z).2.1 (sel i) j |>.trans (hz.2 i (e₂ j))
  have hOwn : q.1=.inl (mark i) ∨ q.2=.inl i := by
    rcases cell with (⟨j,l⟩|⟨⟨j,l⟩,hj⟩)|⟨j,l⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hOwn with h | h
  · refine ⟨Sum.elim 0 (Pi.single (e₂.symm q.2) 1),?_⟩
    funext ⟨u,v⟩
    change (literalPairMatrix362 m (sel i) *ᵥ _) (u,v)=(Pi.single (e₁.symm q.1,e₂.symm q.2) (1:ℂ) : Fin a × Fin b → ℂ) (u,v)
    have hU : e₁ u=q.1 ↔ u=e₁.symm q.1 := by rw [← e₁.apply_eq_iff_eq, e₁.apply_symm_apply]
    have hV : e₂ v=q.2 ↔ v=e₂.symm q.2 := by rw [← e₂.apply_eq_iff_eq, e₂.apply_symm_apply]
    rw [literal_pair_read362,hX,← h]
    simp only [Pi.single_apply,Prod.mk.injEq,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,
      zero_add,hU]
    split_ifs <;> simp_all
  · refine ⟨Sum.elim (Pi.single (e₁.symm q.1) 1) 0,?_⟩
    funext ⟨u,v⟩
    change (literalPairMatrix362 m (sel i) *ᵥ _) (u,v)=(Pi.single (e₁.symm q.1,e₂.symm q.2) (1:ℂ) : Fin a × Fin b → ℂ) (u,v)
    have hU : e₁ u=q.1 ↔ u=e₁.symm q.1 := by rw [← e₁.apply_eq_iff_eq, e₁.apply_symm_apply]
    have hV : e₂ v=q.2 ↔ v=e₂.symm q.2 := by rw [← e₂.apply_eq_iff_eq, e₂.apply_symm_apply]
    rw [literal_pair_read362,hY,← h]
    simp only [Pi.single_apply,Prod.mk.injEq,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,
      add_zero,hV]
    split_ifs <;> simp_all

theorem higher_owned_cell_annihilation574 {a b c p s k d r E : ℕ} {J : Type*}
    (e₁ : Fin a ≃ HigherFirst432 p s) (e₂ : Fin b ≃ HigherSecond432 k d)
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z)
    (cell : PhysicalMixedCell387 mark s (d+1))
    (φ : Module.Dual ℂ (Fin a × Fin b → ℂ))
    (hφ : φ ∈ (range (literalPairMatrix362
      (literalMarkOf294 (higherGramExtension565 e₁ e₂ t z ∘ Sum.inl))
      (sel (higherCellOwner574 cell))).mulVecLin).dualAnnihilator) :
    φ (Pi.single (e₁.symm (higherOwnedCell574 mark cell).1,
      e₂.symm (higherOwnedCell574 mark cell).2) (1:ℂ))=0 :=
  (Submodule.mem_dualAnnihilator _).mp hφ _ (higher_owned_cell_is_pair_direction574 e₁ e₂ mark sel t z hz cell)

#print axioms higher_owned_cell_is_pair_direction574
#print axioms higher_owned_cell_annihilation574
end
end RectangularH3.FortyEight.SmallWide
