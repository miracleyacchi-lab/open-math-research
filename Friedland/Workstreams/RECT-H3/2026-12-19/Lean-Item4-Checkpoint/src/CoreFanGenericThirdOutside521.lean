import CoreFanRadialIntersection314

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact
noncomputable section

private theorem card_except521 {N : ℕ} (i : Fin N) :
    Fintype.card {j : Fin N // j ≠ i} = N-1 := by
  let z : {j : Fin N // j = i} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨i,rfl⟩, fun x => Subtype.ext x.property.symm, fun _ => rfl⟩
  rw [Fintype.card_subtype_compl (fun j : Fin N => j = i),
    Fintype.card_congr z,Fintype.card_unit,Fintype.card_fin]
theorem generic_third_outside521 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r ↪ σ) (hr : c≤r-1) :
    Generic (fun x : σ → ℂ => ∀ j : Fin r,
      Submodule.span ℂ ((literalMarkOf294 (x ∘ inc)).z '' {i | i≠j})=⊤) := by
  classical
  apply generic_forall
  intro j
  obtain ⟨e⟩ : Nonempty (Fin c ↪ {i : Fin r // i≠j}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,card_except521] using hr)
  let pick : Fin c ↪ Fin r := e.trans (Function.Embedding.subtype _)
  let key : Fin c × Fin c → σ := fun p => inc (pick p.2,.inr (.inr p.1))
  have hi : Function.Injective key := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    have hh := inc.injective h
    have h₁ : i=j := pick.injective (congrArg Prod.fst hh)
    have h₂ : k=l := Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd hh))
    exact Prod.ext h₂ h₁
  let P : Matrix (Fin c) (Fin c) (MvPolynomial σ ℂ) := Matrix.of fun k i => X (key (k,i))
  let u : Fin c × Fin c → ℂ := fun p => if p.1=p.2 then 1 else 0
  let x₀ := Function.extend key u (fun _ => 0)
  have hP : P.map (eval x₀)=(1 : Matrix (Fin c) (Fin c) ℂ) := by
    ext k i
    simp [P,x₀,hi.extend_apply,u,Matrix.one_apply]
  have ev (x : σ → ℂ) : eval x P.det = (P.map (eval x)).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
  refine ⟨P.det,?_,?_⟩
  · intro hn
    have h := ev x₀
    rw [hn,map_zero,hP,det_one] at h
    exact zero_ne_one h
  · intro x hx
    have hdet : (P.map (eval x)).det ≠ 0 := (ev x) ▸ hx
    have htop : Submodule.span ℂ (Set.range (P.map (eval x)).col) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.rank_eq_finrank_span_cols,Matrix.rank_of_det_ne_zero hdet,Module.finrank_pi]
    apply top_unique
    rw [← htop]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨pick i,(e i).property,?_⟩
    funext k
    simp [P,key,Matrix.col,literalMarkOf294,Function.comp_apply]

#print axioms generic_third_outside521
end
end RectangularH3.FortyEight.SmallWide
