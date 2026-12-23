import FourDesiredRankSchedule1405
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Append the f reserved marks for the full partners, each immediately
after one private row. Active marks retain their original position. -/
def reservedWidths1520 {R:ℕ} (W:Fin R→ℕ) (f:ℕ) : Fin (R+f)→ℕ :=
  Fin.addCases W (fun _ :Fin f=>1)

theorem reservedWidths_left1520 {R f:ℕ} (W:Fin R→ℕ) (i:Fin R):
    reservedWidths1520 W f (Fin.castAdd f i)=W i:=by simp [reservedWidths1520]
theorem reservedWidths_right1520 {R f:ℕ} (W:Fin R→ℕ) (i:Fin f):
    reservedWidths1520 W f (Fin.natAdd R i)=1:=by simp [reservedWidths1520]
theorem reservedWidths_sum1520 {R:ℕ} (W:Fin R→ℕ) (f:ℕ) :
    (∑ j,reservedWidths1520 W f j)=(∑ j,W j)+f := by
  rw [Fin.sum_univ_add]
  simp [reservedWidths_left1520,reservedWidths_right1520]

def activeTestRows1520 (R f m:ℕ) : PaperTestRows1405 R m ↪ PaperTestRows1405 (R+f) m where
  toFun := fun x=>(Sum.map id (Fin.castAdd f) x.1,x.2)
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    have h1 : Sum.map id (Fin.castAdd f) x=Sum.map id (Fin.castAdd f) y:=congrArg Prod.fst h
    have h2:i=j:=congrArg Prod.snd h
    have hxy:x=y:=by
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl (Sum.inl.inj h1)
        | inr b => cases h1
      | inr a =>
        cases y with
        | inl b => cases h1
        | inr b =>
          have he:Fin.castAdd f a=Fin.castAdd f b:=Sum.inr.inj h1
          exact congrArg Sum.inr (Fin.ext (congrArg (fun x:Fin (R+f)=>x.val) he))
    exact Prod.ext hxy h2

def activeMarkCoeff1520 {R f k:ℕ} (W:Fin R→ℕ)
    (V:∀ j:Fin R,Fin (W j)→Fin k→ℂ) :
    ∀ j:Fin (R+f),Fin (reservedWidths1520 W f j)→Fin k→ℂ :=
  Fin.addCases
    (fun j s=>V j (Fin.cast (reservedWidths_left1520 W j) s))
    (fun _ _ _=>0)

theorem activeMarkCoeff_read1520 {R f k:ℕ} (W:Fin R→ℕ)
    (V:∀ j:Fin R,Fin (W j)→Fin k→ℂ) (j:Fin R)
    (s:Fin (reservedWidths1520 W f (Fin.castAdd f j))) :
    activeMarkCoeff1520 (f:=f) W V (Fin.castAdd f j) s=V j (Fin.cast (reservedWidths_left1520 W j) s) := by
  rw [activeMarkCoeff1520,Fin.addCases_left]

/-- Original d₀=R+2 interpolation rows, with the exact ordinary and
permuted marked intervals retained when f previous-partner marks
are appended. The selected desired matrix is full row rank. -/
theorem active_desired_surj1520 {R f e m k l:ℕ}
    (W:Fin (R+2)→ℕ) (col:∀j:Fin (R+2),Fin (W j)→Fin k)
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ)
    (ρ:Equiv.Perm (Fin R)) (hOrd:∀h:Fin 2,W (ordinaryIdx1405 h)≤e)
    (hSurj:∀ y:Fin (R+2)×Fin m→ℂ,∃ X:Fin k×Fin l→ℂ,∀ j i,
      dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s,x))=y (j,i)) :
    let Wm:=fun j=>W (markedIdx1405 (ρ j))
    let V₀:=fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h))
    let V:=activeMarkCoeff1520 (f:=f) Wm (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
    Function.Surjective ((paperDesiredTests1405 t ζ V₀ V).submatrix (activeTestRows1520 R f m) id).mulVec := by
  classical
  dsimp only
  let Wm:=fun j=>W (markedIdx1405 (ρ j))
  let V₀:=fun h=>paddedTestColumn1405 (hOrd h) (col (ordinaryIdx1405 h))
  let V:=activeMarkCoeff1520 (f:=f) Wm (fun j=>testColumn1405 (col (markedIdx1405 (ρ j))))
  let row : PaperTestRows1405 R m ↪ Fin (R+2)×Fin m :=
    ⟨fun r=>(Sum.elim ordinaryIdx1405 (markedIdx1405∘ρ) r.1,r.2),by
      rintro ⟨x,i⟩ ⟨y,j⟩ h
      have h2:i=j:=congrArg Prod.snd h
      have h1:(Sum.elim ordinaryIdx1405 (markedIdx1405∘ρ) x).val=
          (Sum.elim ordinaryIdx1405 (markedIdx1405∘ρ) y).val:=congrArg (fun a:Fin (R+2)×Fin m=>a.1.val) h
      have hxy:x=y:=by
        cases x with
        | inl a =>
          cases y with
          | inl b => exact congrArg Sum.inl (Fin.ext h1)
          | inr b =>
            change a.val=(ρ b).val+2 at h1
            omega
        | inr a =>
          cases y with
          | inl b =>
            change (ρ a).val+2=b.val at h1
            omega
          | inr b =>
            change (ρ a).val+2=(ρ b).val+2 at h1
            exact congrArg Sum.inr (ρ.injective (Fin.ext (by omega)))
      exact Prod.ext hxy h2⟩
  intro y
  let target:=Function.extend row y (fun _=>0)
  obtain ⟨X,hX⟩:=hSurj target
  refine ⟨X,?_⟩
  funext r
  rcases r with ⟨h|j,i⟩
  · change (∑u:Fin k×Fin l,
      (∑s:Fin e,t i^s.val*V₀ h s u.1)*ζ i u.2*X u)=y (Sum.inl h,i)
    simp_rw [V₀,paddedTestColumn_eval1405 (hOrd h)]
    rw [testColumn_contraction1405,hX]
    exact row.injective.extend_apply y (fun _=>0) (Sum.inl h,i)
  · change (∑u:Fin k×Fin l,
      (∑s:Fin (reservedWidths1520 Wm f (Fin.castAdd f j)),t i^s.val*V (Fin.castAdd f j) s u.1)*ζ i u.2*X u)=y (Sum.inr j,i)
    have he (r:Fin k):
        (∑s:Fin (reservedWidths1520 Wm f (Fin.castAdd f j)),t i^s.val*V (Fin.castAdd f j) s r)=
          ∑s:Fin (Wm j),t i^s.val*testColumn1405 (col (markedIdx1405 (ρ j))) s r := by
      unfold V
      simp_rw [activeMarkCoeff_read1520]
      apply Fintype.sum_equiv (finCongr (reservedWidths_left1520 Wm j))
      intro s
      rfl
    simp_rw [he]
    rw [testColumn_contraction1405,hX]
    exact row.injective.extend_apply y (fun _=>0) (Sum.inr j,i)

#print axioms active_desired_surj1520
end
end RectangularH3.Four.V24
