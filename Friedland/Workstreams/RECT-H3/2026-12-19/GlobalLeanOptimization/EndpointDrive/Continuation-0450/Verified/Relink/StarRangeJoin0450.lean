import StarRowRange0450
namespace RectangularH3.StarBlocks0338

theorem rangeNat_get (P : ℕ → Prop) (u off cnt : ℕ)
    (hlo : off≤u) (hhi : u<off+cnt)
    (h : ∀ i : Fin cnt,P (off+i.val)) : P u := by
  let j : Fin cnt := ⟨u-off,by omega⟩
  have he : off+j.val=u := by dsimp [j];omega
  exact he ▸ h j

theorem rangeFin_get {n : ℕ} (P : Fin n → Prop) (u : Fin n) (off cnt : ℕ)
    (hc : off+cnt≤n) (hlo : off≤u.val) (hhi : u.val<off+cnt)
    (h : ∀ i : Fin cnt,P ⟨off+i.val,by have := i.isLt;omega⟩) : P u := by
  let j : Fin cnt := ⟨u.val-off,by omega⟩
  have he : (⟨off+j.val,by have := j.isLt;omega⟩ : Fin n)=u := by
    apply Fin.ext
    dsimp [j]
    omega
  exact he ▸ h j

#print axioms rangeNat_get
#print axioms rangeFin_get
end RectangularH3.StarBlocks0338
