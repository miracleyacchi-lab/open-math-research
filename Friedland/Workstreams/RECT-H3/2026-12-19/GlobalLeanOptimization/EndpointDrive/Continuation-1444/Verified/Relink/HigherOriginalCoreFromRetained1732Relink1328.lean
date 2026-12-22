import HigherActualPhysicalAnchor1624Relink1328
import HigherActualThreeOwnerCore1732Relink1328
import HigherActualOriginalMarks1732Relink1328
import HigherActualPreservedLead1732Relink1328
import HigherFixedPFromSelectedRecord1422
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial LinearMap Module RectangularH3.FiveCorePoles.Cotangent

abbrev HigherMarkedOwners1732 (n : ℕ) := (Bool ⊕ Unit) ⊕ Fin n

/-- Consume the one retained Schubert/private-rank point and reconstruct
the original actual HIGHER core. Its pure kernel, three-owner lead,
actual marked endpoints and nonzero remaining scalar fibre all use the
same chosen edge table. -/
theorem higher_original_core_from_retained1732
    {I : Type} {B E n : ℕ}
    (T : HigherCellAtom (HigherMarkedOwners1732 n) I (Fin B) E → ℂ)
    (Q : MvPolynomial (HigherCellAtom (HigherMarkedOwners1732 n) I (Fin B) E) ℂ)
    (hQ : eval T Q ≠ 0) :
    let U := Fin B → ℂ
    let H := HigherMarkedOwners1732 n
    let Mx (i : H) := (Matrix.of fun e j => T (.inl (i,j),e) : Matrix (Fin E) (Fin B) ℂ)
    let M (i : H) := (Mx i).mulVecLin
    let L := M (.inl (.inl false))
    let R := M (.inl (.inl true))
    let Fs : Unit ⊕ Fin n → U →ₗ[ℂ] (Fin E → ℂ) :=
      Sum.elim (fun _ => M (.inl (.inr ()))) (fun j => M (.inr j))
    let F3 := Fs (.inl ())
    ∀ (_hI : ∀ i : H, Function.Injective (M i))
      (_hLR : Function.Injective (fun x : U × U => L x.1 + R x.2))
      (_hLF : Function.Injective (fun x : U × U => L x.1 + F3 x.2))
      (_hRF : Function.Injective (fun x : U × U => R x.1 + F3 x.2))
      (_hFull : ∀ i, Function.Surjective (fun x : U × U × U => L x.1 + R x.2.1 + Fs i x.2.2)),
    ∃ (F : higherOwnerRows (Bool ⊕ Unit) n → U →ₗ[ℂ] (Fin E → ℂ))
      (own : Fin 3 → higherOwnerRows (Bool ⊕ Unit) n)
      (S : MvPolynomial (HigherScalarCell1600 H I E) ℂ)
      (g : H → U ≃ₗ[ℂ] U),
      Function.Surjective (higherRowSum F) ∧
      Function.Surjective (higherT0PhysicalSlotLead F own).mulVec ∧
      S ≠ 0 ∧
      (∀ s, eval s S = eval (fun (q,e) => match q with
        | .inl (i,j) => F (higherActualOriginalMarks1732 n i) (g i (Pi.single j 1)) e
        | .inr l => s (l,e)) Q) ∧
      ∃ (K : Type) (C : Basis K ℂ (LinearMap.ker (higherRowSum F))),
        ∀ t, ∃ (x : higherOwnerRows (Bool ⊕ Unit) n → ℂ) (u : U),
          (C t).val = thirdPureRow x u := by
  classical
  dsimp only
  intro hI hLR hLF hRF hFull
  let U := Fin B → ℂ
  let W := Fin E → ℂ
  let H := HigherMarkedOwners1732 n
  let Mx (i : H) := (Matrix.of fun e j => T (.inl (i,j),e) : Matrix (Fin E) (Fin B) ℂ)
  let M (i : H) : U →ₗ[ℂ] W := (Mx i).mulVecLin
  let L := M (.inl (.inl false))
  let R := M (.inl (.inl true))
  let Fs : Unit ⊕ Fin n → U →ₗ[ℂ] W := Sum.elim
    (fun _ => M (.inl (.inr ()))) (fun j => M (.inr j))
  let F3 := Fs (.inl ())
  obtain ⟨e,G,hGl,hGr,hG3,hRL,hRR,hProj,hGonto,C,hC⟩ :=
    higher_actual_three_owner_core1732 L R F3 hLR hLF hRF (hFull (.inl ()))
  obtain ⟨_,_,_,F',hF'I,hFR,hFP⟩ :=
    higher_fixed_p_from_selected_record1422 L R Fs (.inl ())
      (fun i => by cases i with | inl j => exact hI (.inl (.inr j)) | inr j => exact hI (.inr j))
      hFull hLF hRF
  let Froot : H → U →ₗ[ℂ] W := Sum.elim G (fun _ => G (.inr ()))
  let selected : H → U →ₗ[ℂ] W := Sum.elim G (fun j => F' (.inr j))
  let move : H → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hEq (i : H) (y : U) : (e.symm (selected i y)).2 = (e.symm (Froot i y)).2 := by
    apply hProj
    cases i with
    | inl j => rfl
    | inr j =>
      change (LinearMap.range L ⊔ LinearMap.range R).mkQ (F' (.inr j) y) =
        (LinearMap.range L ⊔ LinearMap.range R).mkQ (G (.inr ()) y)
      rw [hG3]
      exact DFunLike.congr_fun (hFP (.inr j)) y
  have hRange (i : H) : LinearMap.range (selected i) = LinearMap.range (M i) := by
    rcases i with (i | j)
    · rcases i with (i|⟨⟩)
      · cases i; exacts [hRL,hRR]
      · rw [show selected (.inl (.inr ())) = G (.inr ()) from rfl,hG3]
        rfl
    · exact hFR (.inr j)
  have hSI (i : H) : Function.Injective (selected i) := by
    rcases i with (i|j)
    · rcases i with (i|⟨⟩)
      · cases i
        · intro x y hh
          change G (.inl false) x = G (.inl false) y at hh
          rw [hGl,hGl] at hh
          exact congrArg Prod.fst (congrArg Prod.fst (e.injective hh))
        · intro x y hh
          change G (.inl true) x = G (.inl true) y at hh
          rw [hGr,hGr] at hh
          exact congrArg Prod.snd (congrArg Prod.fst (e.injective hh))
      · change Function.Injective (G (.inr ()))
        rw [hG3]
        exact hI (.inl (.inr ()))
    · exact hF'I (.inr j)
  obtain ⟨c,S,g,h0,hSimple,hS,hTest⟩ := higher_actual_physical_anchor1624 e Froot selected
    move hEq (fun i h => by cases i with | inl _ => rfl | inr _ => cases h)
    T Q hQ hI hSI hRange
  let HS := {i : H // move i = true}
  let tag (j : Fin n) : HS := ⟨.inr j,rfl⟩
  let VA (j : Fin n) : Unit ⊕ (HS ⊕ HS) := .inr (.inl (tag j))
  let VB (j : Fin n) : Unit ⊕ (HS ⊕ HS) := .inr (.inr (tag j))
  let A (i : ℕ) : Module.End ℂ U :=
    if hi : i<n then Matrix.toLin' (Matrix.of fun u v => c (VA ⟨i,hi⟩,u,v)) else 0
  let B' (i : ℕ) : Module.End ℂ U :=
    if hi : i<n then Matrix.toLin' (Matrix.of fun u v => c (VB ⟨i,hi⟩,u,v)) else 0
  have hSep (i : ℕ) (hi : i<n) : (A i).charpoly.Separable ∧ (B' i).charpoly.Separable := by
    let LA : Matrix (Fin B) (Fin B) ℂ := Matrix.of fun j k => c (VA ⟨i,hi⟩,j,k)
    let LB : Matrix (Fin B) (Fin B) ℂ := Matrix.of fun j k => c (VB ⟨i,hi⟩,j,k)
    have hA : A i = Matrix.toLin' LA := dif_pos hi
    have hB : B' i = Matrix.toLin' LB := dif_pos hi
    rw [hA,hB,Matrix.charpoly_toLin',Matrix.charpoly_toLin']
    have ha : (higherEdgeAffineTable (fun _ : HS ⊕ HS => Sum.inl ()) Sum.inr
          (fun _ => 0) (.inl (tag ⟨i,hi⟩))).map (eval c) = LA := by
      rw [higher_actual_edge_literal_readback]
      ext j k
      simp [LA,VA,h0]
    have hb : (higherEdgeAffineTable (fun _ : HS ⊕ HS => Sum.inl ()) Sum.inr
          (fun _ => 0) (.inr (tag ⟨i,hi⟩))).map (eval c) = LB := by
      rw [higher_actual_edge_literal_readback]
      ext j k
      simp [LB,VB,h0]
    exact ⟨ha ▸ hSimple (.inl (tag ⟨i,hi⟩)),hb ▸ hSimple (.inr (tag ⟨i,hi⟩))⟩
  let F := higherOwnerTable G (.inr ()) (.inl false) (.inl true) A B' n
  obtain ⟨C',hC'⟩ := higher_actual_owner_iteration1312 G (.inr ()) (.inl false) (.inl true)
    A B' n hSep C hC
  let e3 : Fin 3 ≃ Bool ⊕ Unit := Fintype.equivOfCardEq (by simp)
  obtain ⟨hOnto,hLead⟩ := higher_actual_preserved_lead1732 G (.inl false) (.inl true)
    (.inr ()) A B' n hGonto e3
  refine ⟨F,higherOwnerKeep n ∘ e3,S,g,hOnto,hLead,hS,?_,_,C',hC'⟩
  intro s
  rw [hTest]
  apply congrArg (fun u => eval u Q)
  funext a
  rcases a with ⟨q,e0⟩
  rcases q with (⟨i,j⟩|t)
  · have hM := higher_actual_original_marks_read1732 G A B' n
    change ((LinearMap.toMatrix' (Froot i) + _ + _) *ᵥ g i (Pi.single j 1)) e0 = _
    change _ = F (higherActualOriginalMarks1732 n i) (g i (Pi.single j 1)) e0
    rcases i with (i|i)
    · have hRow : F (higherActualOriginalMarks1732 n (.inl i)) = G i := hM.1 i
      rw [hRow]
      have hz (m k : Fin B) : c ((Sum.inl () : Unit ⊕ (HS ⊕ HS)),m,k)=0 := h0 m k
      have hzM : (Matrix.of fun (_ _ : Fin B) => (0:ℂ)) = (0 : Matrix (Fin B) (Fin B) ℂ) := rfl
      simp [Froot,move,hz,hzM]
    · have hRow : F (higherActualOriginalMarks1732 n (.inr i)) = G (.inr ()) +
          (G (.inl false)).comp (A i.val) + (G (.inl true)).comp (B' i.val) := hM.2 i
      rw [hRow]
      simp only [Froot,Sum.elim_inr,move,A,B',dif_pos i.isLt]
      simp only [VA,VB]
      rw [Matrix.add_mulVec,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      simp only [LinearMap.toMatrix'_mulVec, LinearMap.add_apply, LinearMap.comp_apply,hGl,hGr]
      all_goals rfl
  · rfl

#print axioms higher_original_core_from_retained1732
end RectangularH3.LowDeficit
