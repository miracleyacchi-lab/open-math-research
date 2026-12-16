import SelectedY28

/-! Generic marked vectors restricted to any prescribed owner list,
    and the integer check ensuring their ambient families span. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {σ : Type*} {p a b c r : ℕ}

theorem axis_marks28 (L : Fin p × Fin a ↪ σ) (hp : p ≤ a) :
    Contact.Generic (fun z : σ → ℂ => LinearIndependent ℂ
      (fun i k => z (L (i,k)))) := by
  classical
  let A : Matrix (Fin a) (Fin p) (MvPolynomial σ ℂ) :=
    Matrix.of fun k i => X (L (i,k))
  let e := Fin.castLEEmb hp
  let u : Fin p × Fin a → ℂ := fun q => if q.2 = e q.1 then 1 else 0
  let z := Function.extend L u 0
  have he (v : Fin p → ℂ) (i) : (A.map (eval z)).mulVec v (e i) = v i := by
    simp [A,Matrix.mulVec,dotProduct,z,L.injective.extend_apply,u,e.injective.eq_iff,ite_mul]
  have h : Function.Injective (A.map (eval z)).mulVec := by
    intro v w h
    funext i
    rw [← he v i,h,he]
  apply (independent_open28 A z (Matrix.mulVec_injective_iff.mp h)).mono
  intro x hx
  have hA : (A.map (eval x)).col = fun i k => x (L (i,k)) := by
    funext i k
    simp [A]
  rwa [hA] at hx

theorem owner_marks28 (t : Fin p ↪ Fin r) (hp : p ≤ a) (hb : p ≤ b) :
    Contact.Generic (fun z : TripleMarks28 r a b c → ℂ =>
      LinearIndependent ℂ (xMark28 z ∘ t) ∧ LinearIndependent ℂ (yMark28 z ∘ t)) := by
  let X : Fin p × Fin a ↪ TripleMarks28 r a b c :=
    ⟨fun q => .inl (t q.1,.inl q.2),by
      rintro ⟨i,k⟩ ⟨j,l⟩ h
      simpa [t.injective.eq_iff] using h⟩
  let Y : Fin p × Fin b ↪ TripleMarks28 r a b c :=
    ⟨fun q => .inl (t q.1,.inr q.2),by
      rintro ⟨i,k⟩ ⟨j,l⟩ h
      simpa [t.injective.eq_iff] using h⟩
  exact (axis_marks28 X hp).and (axis_marks28 Y hb)

theorem strict_labels28 (hs : Strict a b c) : c < expected a b c := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hu := hs.upper
  have he : a*b=(a-1)*(b-1)+(a-1)+(b-1)+1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  unfold Upper at hu
  have h : a*b*c ≤ (a+b+c-2)*expected a b c :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mp le_rfl
  have hl : (a+b+c-2)*c < a*b*c :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact Nat.lt_of_mul_lt_mul_left (hl.trans_le h)

#print axioms axis_marks28
#print axioms owner_marks28
#print axioms strict_labels28
end
end RectangularH3.FortyEight
