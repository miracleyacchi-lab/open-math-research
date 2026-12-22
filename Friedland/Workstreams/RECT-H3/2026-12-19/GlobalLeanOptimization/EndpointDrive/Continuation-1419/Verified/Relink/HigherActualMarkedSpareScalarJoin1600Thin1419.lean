import HigherActualSpareLoad1522Relink1328
import HigherActualT0RecordLoadsRelink1300

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

universe u v z t m j y

/-- Expose the literal marked subset of the joined product basis. The
frozen scalar marks are not chosen back from a span or refactored. -/
theorem higher_actual_marked_spare_scalar_join1600
    {I : Type u} {J₀ : Type (max v z)} {U : Type z} {W : Type t}
    {M : Type m} {J : Type j} {Y : Type y}
    [Fintype I] [DecidableEq I] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    (F : I → U →ₗ[ℂ] W) (S : ℕ → Type v)
    (owner : ∀ n, S n → I) (vec : ∀ n, S n → U)
    (n : ℕ) (hv : ∀ i < n, LinearIndependent ℂ (vec i)) (scale : ℂ)
    (core : Basis J₀ ℂ (LinearMap.ker (higherRowSum F)))
    (hpure : ∀ j, ∃ (x : I → ℂ) (u : U), (core j).val = thirdPureRow x u)
    (B : Basis (M ⊕ J) ℂ ((I ⊕ Fin n) → Y))
    (mark : M → I) (my : M → Y) (spare : J → Fin n) (sy : J → Y)
    (base : J → I → ℂ) (own : Fin 3 → I)
    (slot : ∀ j : J, Fin 3 → S (spare j).val)
    (hown : ∀ j l, owner (spare j).val (slot j l) = own l)
    (hMark : ∀ m, B (.inl m) = thirdPureRow (Pi.single (.inl (mark m)) 1) (my m))
    (hSpare : ∀ j, B (.inr j) =
      thirdPureRow (Pi.single (.inr (spare j)) 1 + Sum.elim (base j) (fun _ => 0)) (sy j)) :
    let V := fun j l => vec (spare j).val (slot j l)
    let load := fun j => ∑ l, (scale • F (own l) (V j l) + ∑ i, base j i • F i (V j l))
    let C := higher_t0_load_row B load
    ∃ G : I ⊕ Fin n → U →ₗ[ℂ] W,
      (∀ i, G (.inl i) = F i) ∧
      (∀ j l, G (.inr (spare j)) (V j l) = scale • F (own l) (V j l)) ∧
      ∃ (K : Type (max v z m j))
        (basis : Basis K ℂ (LinearMap.ker (higher_t0_quotient G C))),
        ∃ emb : M ↪ K,
          (∀ m, (basis (emb m)).val =
            (0, thirdPureRow (Pi.single (.inl (mark m)) 1) (my m))) ∧
          ∀ k, ∃ (x : I ⊕ Fin n → ℂ) (u : U) (y : Y),
            (basis k).val = (thirdPureRow x u, thirdPureRow x y) := by
  classical
  dsimp only
  let V := fun j l => vec (spare j).val (slot j l)
  let load := fun j => ∑ l, (scale • F (own l) (V j l) + ∑ i, base j i • F i (V j l))
  let C := higher_t0_load_row B load
  let x₀ : J → I ⊕ Fin n → ℂ := fun j => Sum.elim (base j) (fun _ => 0)
  obtain ⟨G,hG,hAll,K,Bh,hBh⟩ :=
    higher_actual_spare_row_sum1522 F S owner vec n hv scale core hpure
  have hs (j : J) (l : Fin 3) : G (.inr (spare j)) (V j l) = scale • F (own l) (V j l) := by
    simpa only [V,hown] using hAll (spare j) (slot j l)
  have hs' (j : J) (l : Fin 3) : G (.inr (spare j)) (V j l) = scale • G (.inl (own l)) (V j l) := by
    rw [hG,hs]
  obtain ⟨hFixed,hLoads,_⟩ := higher_t0_loads_exact_record B load
  have hl (j : J) :
      (∑ l, (scale • G (.inl (own l)) (V j l) + ∑ i, x₀ j i • G i (V j l))) =
        ∑ i, ((Pi.single (.inr (spare j)) (1:ℂ) : (I ⊕ Fin n) → ℂ) + x₀ j) i • C i (sy j) := by
    have he : higherRowSum C (B (.inr j)) = load j := hLoads j
    rw [hSpare,higherRowSum_pure] at he
    rw [he]
    change _ = ∑ l, (scale • F (own l) (V j l) + ∑ i, base j i • F i (V j l))
    simpa only [hs'] using higher_actual_spare_load1522 F G hG (spare j) own (V j) scale (hs j) (base j)
  obtain ⟨Q,hc,hm,hj⟩ := higher_t0_same_quotient_kernel_basis G C Bh B
    (Sum.inl ∘ mark) my (Sum.inr ∘ spare) x₀ sy (Sum.inl ∘ own) V scale
    hMark hSpare hFixed hs' hl
  let emb : M ↪ K ⊕ (M ⊕ J) :=
    ⟨fun m => .inr (.inl m),Sum.inr_injective.comp Sum.inl_injective⟩
  refine ⟨G,hG,hs,_,Q,emb,?_ ,?_⟩
  · exact hm
  · rintro (k|(k|k))
    · obtain ⟨x,u,hu⟩ := hBh k
      refine ⟨x,u,0,?_⟩
      rw [hc,hu,thirdPureRow_zero]
    · refine ⟨Pi.single (.inl (mark k)) 1,0,my k,?_⟩
      rw [hm,thirdPureRow_zero]
      rfl
    · exact ⟨_,_,_,hj k⟩

#print axioms higher_actual_marked_spare_scalar_join1600
end RectangularH3.LowDeficit
