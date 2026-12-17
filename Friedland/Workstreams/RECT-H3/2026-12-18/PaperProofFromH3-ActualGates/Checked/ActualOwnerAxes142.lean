import ActualOwnerRank142

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c p : ℕ}

theorem actualOwnerAxis142 {σ : Type*} (e : Fin p × Fin a ↪ σ) (hp : p ≤ a) :
    Contact.Generic (fun z : σ → ℂ => LinearIndependent ℂ (fun l j => z (e (l,j)))) := by
  let M : Matrix (Fin a) (Fin p) (MvPolynomial σ ℂ) := fun j l => X (e (l,j))
  have hcol (z : σ → ℂ) (l : Fin p) : (M.map (eval z)).col l = fun j => z (e (l,j)) := by
    funext j
    exact eval_X _
  have eq (z : σ → ℂ) : Function.Injective (M.map (eval z)).mulVec ↔
      LinearIndependent ℂ (fun l j => z (e (l,j))) := by
    rw [Matrix.mulVec_injective_iff]
    have hh : (M.map (eval z)).col = fun l j => z (e (l,j)) := funext (hcol z)
    rw [hh]
  let f : Fin p ↪ Fin a := Fin.castLEEmb hp
  let zz : σ → ℂ := Function.extend e (fun (l,j) => if j = f l then (1 : ℂ) else 0) 0
  apply (Contact.generic_injective M ⟨zz,?_⟩).mono (fun z hz => (eq z).mp hz)
  apply (eq zz).mpr
  rw [Fintype.linearIndependent_iff]
  intro q hq i
  have hh := congrFun hq (f i)
  simpa [zz,Function.Injective.extend_apply e.injective,Finset.sum_apply, f.injective.eq_iff,
    mul_ite] using hh

theorem actualOwnerAxes142 (f : Fin p ↪ Fin r) (ha : p ≤ a) (hb : p ≤ b) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ (xAt z ∘ f) ∧ LinearIndependent ℂ (yAt z ∘ f)) := by
  let ex : Fin p × Fin a ↪ Marks r a b c :=
    ⟨fun ij => .inl (f ij.1,.inl ij.2), by
      rintro ⟨i,j⟩ ⟨k,l⟩ he
      simp only [Sum.inl.injEq,Prod.mk.injEq] at he
      exact Prod.ext (f.injective he.1) he.2⟩
  let ey : Fin p × Fin b ↪ Marks r a b c :=
    ⟨fun ij => .inl (f ij.1,.inr ij.2), by
      rintro ⟨i,j⟩ ⟨k,l⟩ he
      simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at he
      exact Prod.ext (f.injective he.1) he.2⟩
  exact (actualOwnerAxis142 ex ha).and (actualOwnerAxis142 ey hb)

#print axioms actualOwnerAxes142
end
end RectangularH3.FortyEight.Mixed
