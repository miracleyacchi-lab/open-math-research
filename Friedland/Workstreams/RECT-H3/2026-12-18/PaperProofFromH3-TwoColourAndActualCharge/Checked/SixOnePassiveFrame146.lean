import SixOneOrdinaryBank142
import SixOneCommonSurj140

/-! At a fixed receiver, hold the active matrix and all quotient maps
fixed. The ordinary passive sources vary in one polynomial tuple of
actual basis matrices and exterior third vectors. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix MvPolynomial
noncomputable section
variable {F I L A H : Type*} [Field F]
variable {S : H → Type*} [∀ h,Fintype (S h)]

abbrev PassiveVars (S : H→Type*) (L : Type*) :=
  Σ h, (S h × S h) ⊕ (S h × L)

def passiveTuple (U : ∀ h,Matrix (S h) (S h) F) (Z : ∀ h,S h→L→F) :
    PassiveVars S L → F :=
  fun t => t.2.elim (fun ij => U t.1 ij.1 ij.2) (fun ij => Z t.1 ij.1 ij.2)

def passiveBasisPoly (S : H→Type*) (L : Type*) (h : H) :
    Matrix (S h) (S h) (MvPolynomial (PassiveVars S L) F) :=
  Matrix.of fun i j => X ⟨h,Sum.inl (i,j)⟩

def passiveBasis (p : PassiveVars S L→F) (h : H) : Matrix (S h) (S h) F :=
  Matrix.of fun i j => p ⟨h,Sum.inl (i,j)⟩

def passiveThird (p : PassiveVars S L→F) (h : H) (j : S h) (l : L) : F :=
  p ⟨h,Sum.inr (j,l)⟩

def passiveBank (M : Matrix (I×L) A F) (Q : ∀ h,Matrix I (S h) F)
    (U : ∀ h,Matrix (S h) (S h) F) (Z : ∀ h,S h→L→F) :
    Matrix (I×L) (A ⊕ Σ h,S h) F :=
  Matrix.of fun il s => s.elim (fun a => M il a)
    (fun t => (Q t.1*U t.1) il.1 t.2 * Z t.1 t.2 il.2)

def passiveBankPoly (M : Matrix (I×L) A F) (Q : ∀ h,Matrix I (S h) F) :
    Matrix (I×L) (A ⊕ Σ h,S h) (MvPolynomial (PassiveVars S L) F) :=
  Matrix.of fun il s => s.elim (fun a => C (M il a))
    (fun t =>
      ((Q t.1).map (C : F →+* MvPolynomial (PassiveVars S L) F) * passiveBasisPoly (F:=F) S L t.1) il.1 t.2 *
        X ⟨t.1,Sum.inr (t.2,il.2)⟩)

theorem passiveBankPoly_eval (M : Matrix (I×L) A F) (Q : ∀ h,Matrix I (S h) F)
    (p : PassiveVars S L→F) :
    (passiveBankPoly M Q).map (eval p)=passiveBank M Q (passiveBasis p) (passiveThird p) := by
  have hB (h : H) : (passiveBasisPoly (F:=F) S L h).map (eval p)=passiveBasis p h := by
    ext i j
    exact eval_X _
  have hQ (h : H) : ((Q h).map (C : F→+* MvPolynomial (PassiveVars S L) F)).map (eval p)=Q h := by
    ext i j
    exact eval_C _
  have hmul (h : H) :
      (((Q h).map (C : F →+* MvPolynomial (PassiveVars S L) F)) * passiveBasisPoly (F:=F) S L h).map (eval p)=Q h*passiveBasis p h := by
    rw [Matrix.map_mul,hB,hQ]
  ext il s
  rcases s with a|⟨h,j⟩
  · exact eval_C _
  · change eval p (((Q h).map (C : F →+* MvPolynomial (PassiveVars S L) F) * passiveBasisPoly (F:=F) S L h) il.1 j *
        X ⟨h,Sum.inr (j,il.2)⟩) =
      (Q h*passiveBasis p h) il.1 j * passiveThird p h j il.2
    rw [map_mul,eval_X]
    change (((Q h).map (C : F →+* MvPolynomial (PassiveVars S L) F) * passiveBasisPoly (F:=F) S L h).map (eval p)) il.1 j *
      passiveThird p h j il.2 = _
    rw [hmul]

variable [Fintype H]

def passiveGuard (S : H→Type*) [∀ h,Fintype (S h)] (L : Type*) : MvPolynomial (PassiveVars S L) F := by
  classical exact ∏ h : H,(passiveBasisPoly (F:=F) S L h).det

theorem passiveGuard_eval (p : PassiveVars S L→F) :
    eval p (passiveGuard S L)=(by classical exact ∏ h : H,(passiveBasis p h).det) := by
  classical
  unfold passiveGuard
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro h _
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  exact eval_X _

theorem passiveGuard_nonzero : (passiveGuard S L : MvPolynomial (PassiveVars S L) F)≠0 := by
  classical
  let p := passiveTuple (fun h => (1 : Matrix (S h) (S h) F)) (fun _ _ (_ : L) => 0)
  have he : eval p (passiveGuard S L)=1 := by
    rw [passiveGuard_eval]
    have hb (h : H) : passiveBasis p h=1 := rfl
    simp [hb]
  intro h
  rw [h,map_zero] at he
  exact zero_ne_one he

variable [Fintype I] [Fintype L] [Fintype A]

theorem passive_bank_local_witness (M : Matrix (I×L) A F) (Q : ∀ h,Matrix I (S h) F)
    (hQ : ∀ h,Function.Surjective (Q h).mulVec)
    (hb : Fintype.card I*Fintype.card L ≤
      Module.finrank F (LinearMap.range M.mulVecLin)+Fintype.card (Σ h,S h)) :
    ∃ p : PassiveVars S L→F,Function.Surjective ((passiveBankPoly M Q).map (eval p)).mulVec := by
  classical
  obtain ⟨a,b,hab⟩ := ordinary_bank_surj M hb
  let e := Fintype.equivFin (Σ h,S h)
  choose x hx using fun h j => hQ h (a (e ⟨h,j⟩))
  let U (h : H) : Matrix (S h) (S h) F := Matrix.of fun i j => x h j i
  let Z (h : H) (j : S h) : L→F := b (e ⟨h,j⟩)
  let E : (A ⊕ Σ h,S h) ≃ (A ⊕ Fin (Fintype.card (Σ h,S h))) :=
    Equiv.sumCongr (Equiv.refl A) e
  refine ⟨passiveTuple U Z,?_⟩
  rw [passiveBankPoly_eval]
  have hbank : passiveBank M Q U Z=(appendOrdinary M a b).submatrix id E := by
    ext il t
    rcases t with t|⟨h,j⟩
    · rfl
    · have hm : (Q h*U h) il.1 j=a (e ⟨h,j⟩) il.1 := congrFun (hx h j) il.1
      change (Q h*U h) il.1 j * Z h j il.2 =
        a (e ⟨h,j⟩) il.1 * b (e ⟨h,j⟩) il.2
      rw [hm]
  change Function.Surjective (passiveBank M Q U Z).mulVec
  rw [hbank]
  intro t
  obtain ⟨x,hx⟩ := hab t
  refine ⟨x ∘ E,?_⟩
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (x ∘ E) ∘ E.symm=x := by funext i; simp [Function.comp_apply]
  rw [he,hx]
  rfl

variable [Infinite F]

/-- At one fixed receiver, passive ordered bases REALLY can be kept
invertible while completing the actual active frame by ordinary rows.
No change of the fixed active matrix or the prescribed target projections
is used. -/
theorem passive_frame_completion (M : Matrix (I×L) A F) (Q : ∀ h,Matrix I (S h) F)
    (hQ : ∀ h,Function.Surjective (Q h).mulVec)
    (hb : Fintype.card I*Fintype.card L ≤
      Module.finrank F (LinearMap.range M.mulVecLin)+Fintype.card (Σ h,S h)) :
    ∃ (U : ∀ h,Matrix (S h) (S h) F) (Z : ∀ h,S h→L→F),
      (∀ h,Function.Surjective (U h).mulVec) ∧
      Function.Surjective (passiveBank M Q U Z).mulVec := by
  classical
  let B : Unit → Matrix (I×L) (A ⊕ Σ h,S h) (MvPolynomial (PassiveVars S L) F) :=
    fun _ => passiveBankPoly M Q
  obtain ⟨p,hp,hB⟩ := normalized_common_receiver_open B
    (fun _ => passive_bank_local_witness M Q hQ hb) (passiveGuard_nonzero (S:=S) (L:=L))
  refine ⟨passiveBasis p,passiveThird p,fun h => ?_,?_⟩
  · rw [passiveGuard_eval] at hp
    exact Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr ((Finset.prod_ne_zero_iff.mp hp h (Finset.mem_univ h)).isUnit))
  · have hh := hB ()
    change Function.Surjective ((passiveBankPoly M Q).map (eval p)).mulVec at hh
    rwa [passiveBankPoly_eval] at hh

#print axioms passiveGuard_nonzero
#print axioms passive_bank_local_witness
#print axioms passive_frame_completion
end
end RectangularH3.FirstAxes.SixOne
