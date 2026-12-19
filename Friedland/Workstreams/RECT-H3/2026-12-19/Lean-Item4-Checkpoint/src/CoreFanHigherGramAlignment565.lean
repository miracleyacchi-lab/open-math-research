import CoreFanHigherLiteralAmbient416
import CoreFanLiteralRankOpen294
import SmallWideCoreCharts149

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial RectangularH3.Contact

/-- A principal open on base plus auxiliary variables restricts to a
principal open on the base for one fixed choice of auxiliary variables. -/
theorem generic_fixed_auxiliary565 {σ τ : Type*}
    (P : (σ ⊕ τ → ℂ) → Prop) (hP : Generic P) :
    ∃ t : τ → ℂ, Generic (fun x : σ → ℂ => P (Sum.elim x t)) := by
  obtain ⟨f,hf,hP⟩ := hP
  have hx : ∃ x : σ ⊕ τ → ℂ, eval x f≠0 :=
    (show Generic (fun x => eval x f≠0) from ⟨f,hf,fun _ h => h⟩).nonempty
  obtain ⟨x,hx⟩ := hx
  let t := x ∘ Sum.inr
  let subst : σ ⊕ τ → MvPolynomial σ ℂ := Sum.elim X (C ∘ t)
  have hEval (u : σ → ℂ) : eval u (bind₁ subst f)=eval (Sum.elim u t) f := by
    have he : (aeval u) ∘ subst=Sum.elim u t := by
      funext i
      cases i <;> simp [subst]
    change aeval u (bind₁ subst f)=aeval (Sum.elim u t) f
    rw [aeval_bind₁]
    exact congrArg (fun v : σ ⊕ τ → ℂ => aeval v f) he
  have h₀ : Sum.elim (x ∘ Sum.inl) t=x := by funext i; cases i <;> rfl
  refine ⟨t,bind₁ subst f,fun h => hx ?_,fun u hu => hP _ ((hEval u).symm ▸ hu)⟩
  rw [← h₀,← hEval,h,map_zero]

abbrev HigherGramPair565 (a b r : ℕ) := (Fin r × Fin a) ⊕ (Fin r × Fin b)
abbrev HigherGramExtra565 (J : Type*) (c r : ℕ) := (Fin r × Fin c) ⊕ J

def higherGramSplit565 {a b c r : ℕ} {J : Type*} :
    HigherGramPair565 a b r ⊕ HigherGramExtra565 J c r ≃ Arm293 a b c r ⊕ J where
  toFun
    | .inl (.inl (i,j)) => .inl (i,.inl j)
    | .inl (.inr (i,j)) => .inl (i,.inr (.inl j))
    | .inr (.inl (i,j)) => .inl (i,.inr (.inr j))
    | .inr (.inr j) => .inr j
  invFun
    | .inl (i,.inl j) => .inl (.inl (i,j))
    | .inl (i,.inr (.inl j)) => .inl (.inr (i,j))
    | .inl (i,.inr (.inr j)) => .inr (.inl (i,j))
    | .inr j => .inr (.inr j)
  left_inv := by
    rintro ((⟨i,j⟩|⟨i,j⟩)|(⟨i,j⟩|j)) <;> rfl
  right_inv := by rintro (⟨i,j|(j|j)⟩|j) <;> rfl

def higherPairEmbedding565 {a b r E : ℕ} {U V : Type}
    (e₁ : Fin a ≃ U) (e₂ : Fin b ≃ V) :
    HigherGramPair565 a b r ↪ HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) U V) (Fin r) (Fin E) :=
  (Equiv.sumCongr ((Equiv.refl _).prodCongr e₁) ((Equiv.refl _).prodCongr e₂)).toEmbedding.trans
    Function.Embedding.inl

def higherGramExtension565 {a b c r E : ℕ} {U V : Type} {J : Type*}
    (e₁ : Fin a ≃ U) (e₂ : Fin b ≃ V)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) U V) (Fin r) (Fin E) → ℂ) :
    Arm293 a b c r ⊕ J → ℂ :=
  (Sum.elim (z ∘ higherPairEmbedding565 e₁ e₂) t) ∘ higherGramSplit565.symm

theorem higher_gram_extension_exact565 {a b c r E : ℕ} {U V : Type} {J : Type*}
    (e₁ : Fin a ≃ U) (e₂ : Fin b ≃ V)
    (t : HigherGramExtra565 J c r → ℂ)
    (z : HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) U V) (Fin r) (Fin E) → ℂ) :
    let m := literalMarkOf294 (higherGramExtension565 e₁ e₂ t z ∘ Sum.inl)
    (∀ i j, m.x i j=z (.inl (.inl (i,e₁ j)))) ∧
    (∀ i j, m.y i j=z (.inl (.inr (i,e₂ j)))) ∧
    (∀ i j, m.z i j=t (.inl (i,j))) ∧
    ∀ j, higherGramExtension565 e₁ e₂ t z (.inr j)=t (.inr j) := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

/-- The literal higher record and raw Gram opens have one common original
pair configuration, with fixed third marks and raw free coordinates as
the record variables vary. The external quotient completion is unhindered. -/
theorem higher_gram_fixed_extension_generic565 {a b c r E : ℕ} {U V : Type} {J : Type*}
    (e₁ : Fin a ≃ U) (e₂ : Fin b ≃ V) (P : (Arm293 a b c r ⊕ J → ℂ) → Prop)
    (hP : Generic P) :
    ∃ t : HigherGramExtra565 J c r → ℂ,
      Generic (fun z : HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) U V) (Fin r) (Fin E) → ℂ =>
        P (higherGramExtension565 e₁ e₂ t z)) := by
  have hg := generic_injective_pull149 higherGramSplit565.symm.toEmbedding P hP
  obtain ⟨t,ht⟩ := generic_fixed_auxiliary565 _ hg
  exact ⟨t,generic_injective_pull149 (higherPairEmbedding565 e₁ e₂) _ ht⟩

#print axioms generic_fixed_auxiliary565
#print axioms higher_gram_fixed_extension_generic565
end RectangularH3.FortyEight.SmallWide
