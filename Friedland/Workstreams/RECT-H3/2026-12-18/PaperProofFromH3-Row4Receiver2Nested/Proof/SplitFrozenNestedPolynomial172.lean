import SplitFrozenSuccessor171
import SplitFixedFrame160
import SplitProjectedGate160
import SplitNested158

namespace RectangularH3.SmallWide.Split172
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split161 RectangularH3.SmallWide.Split171
noncomputable section

variable {r b m s t d u v o i : ℕ}

abbrev P (r b : ℕ) := MvPolynomial (RawVar r b) ℂ
abbrev Index (u v o i : ℕ) := (Fin u ⊕ Fin v) ⊕ (Fin o ⊕ Fin i)

/-- Raw labels are distinct across owner, physical successor, receiver
and external ordinary banks. Reserved marks are addressed *within* the
successor head; they are intentionally not part of the ordinary bank. -/
structure Labels (r m s t o i : ℕ) where
  donor : Fin m ↪ Fin r
  successor : Fin s ↪ Fin r
  receiver : Fin t ↪ Fin r
  ordinary : Fin o ↪ Fin r
  reserved : Fin i ↪ Fin s
  distinct : Function.Injective (Sum.elim donor (Sum.elim successor (Sum.elim receiver ordinary)))

def nestedCoeff (w : ℕ) (E : Fin (b-s) ⊕ Fin d ≃ Fin m)
    (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d)
    (X : Matrix (Fin m) (Fin (b-s)) ℂ) : Fin u ⊕ Fin v → Fin m → ℂ :=
  Sum.elim (fun j => Pi.single (U j) 1)
    (fun j => coreMask w (donorFrame E X (V j)))

/-- Literal nested middle rows in a fixed successor chart S. The
reserved branch uses the actual labelled successor row. -/
def nestedRow (B : Labels r m s t o i)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (E : Fin (b-s) ⊕ Fin d ≃ Fin m)
    (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d) (w : ℕ) :
    Index u v o i → Fin b → P r b
  | .inl (.inl j) => rawPoly (B.donor (U j))
  | .inl (.inr j) => vecMul (fun k : Fin m =>
      if k.val<w then donorFrame E
        (markRows B.donor * polyHead (b:=b) (s:=s) S (markRows B.successor)) (V j) k else 0)
      (markRows B.donor)
  | .inr (.inl j) => rawPoly (B.ordinary j)
  | .inr (.inr j) => rawPoly (B.successor (B.reserved j))

/-- Column order is a parameter, so this also admits exact frozen
receipt order instead of any prescribed concatenation order. -/
def frozenNestedMatrix (B : Labels r m s t o i)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d)
    (w : ℕ) (J : Index u v o i ≃ Fin (b-t)) :
    Matrix (Fin (b-t)) (Fin (b-t)) (P r b) := fun k j =>
  vecMul (nestedRow B S E U V w (J.symm j)) (polyHead (b:=b) (s:=t) D (markRows B.receiver)) k

theorem evalMarkRows {n : ℕ} (B : Fin n→Fin r) (y : ListOf r b) :
    (markRows (b:=b) B).map (eval (fun x => y x.1 x.2))=labels y B := by
  apply Matrix.ext
  intro j k
  change eval (fun x : RawVar r b => y x.1 x.2) (rawPoly (B j) k)=y (B j) k
  simp only [rawPoly,eval_X]

theorem eval_nestedRow
    (B : Labels r m s t o i)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (E : Fin (b-s) ⊕ Fin d ≃ Fin m)
    (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d) (w : ℕ) (y : ListOf r b) (j : Index u v o i) :
    (fun k => eval (fun x => y x.1 x.2) (nestedRow B S E U V w j k)) =
      match j with
      | .inl h => vecMul (nestedCoeff w E U V
          (labels y B.donor * literalHeadQuotient (s:=s) (b:=b) S (labels y B.successor)) h)
          (labels y B.donor)
      | .inr (.inl h) => y (B.ordinary h)
      | .inr (.inr h) => y (B.successor (B.reserved h)) := by
  let p : RawVar r b→ℂ := fun x => y x.1 x.2
  rcases j with (h|h)|(h|h)
  · funext k
    change eval p (rawPoly (B.donor (U h)) k) =
      vecMul (Pi.single (U h) 1) (labels y B.donor) k
    rw [Matrix.single_one_vecMul]
    simp only [rawPoly,eval_X]
    rfl
  · let A := markRows B.donor*polyHead (b:=b) (s:=s) S (markRows B.successor)
    change eval p ∘ (vecMul (fun k : Fin m => if k.val<w then donorFrame E A (V h) k else 0)
      (markRows B.donor)) = vecMul (coreMask w (donorFrame E
        (labels y B.donor*literalHeadQuotient (b:=b) (s:=s) S (labels y B.successor)) (V h)))
        (labels y B.donor)
    rw [map_vecMul_cleared,evalMarkRows]
    have hA : A.map (eval p)=labels y B.donor*literalHeadQuotient (b:=b) (s:=s) S (labels y B.successor) := by
      unfold A
      rw [Matrix.map_mul,eval_polyHead,evalMarkRows,evalMarkRows]
    have hd : (donorFrame E A).map (eval p) =
        donorFrame E (labels y B.donor*literalHeadQuotient (b:=b) (s:=s) S (labels y B.successor)) := by
      rw [map_donorFrame,hA]
    congr 1
    funext k
    change eval p (if k.val<w then donorFrame E A (V h) k else 0)=_
    by_cases hk : k.val<w
    · rw [if_pos hk]
      exact (congrFun (congrFun hd (V h)) k).trans (by simp [coreMask,hk])
    · rw [if_neg hk,map_zero]
      simp [coreMask,hk]
  · funext k
    change eval p (rawPoly (B.ordinary h) k)=_
    simp only [rawPoly,eval_X]
    rfl
  · funext k
    change eval p (rawPoly (B.successor (B.reserved h)) k)=_
    simp only [rawPoly,eval_X]
    rfl

private def scatterRaw {I : Type*} (l : I→Fin r) (X : I→Coords b) : ListOf r b := by
  classical
  exact fun j => if h : ∃ k,l k=j then X (Classical.choose h) else 0

private theorem scatterRaw_at {I : Type*} (l : I→Fin r) (X : I→Coords b)
    (hl : Function.Injective l) (j : I) : scatterRaw l X (l j)=X j := by
  have he : ∃ k,l k=l j := ⟨j,rfl⟩
  have hj : Classical.choose he=j := hl (Classical.choose_spec he)
  simp only [scatterRaw,dif_pos he,hj]

set_option maxRecDepth 4000 in
/-- Nonsingular specialization of the literal three-bank polynomial
matrix, with both ordered quotient charts frozen before this local
witness. The donor seed is attained *exactly* under the actual
successor-head quotient in the original S coordinates. -/
theorem frozen_nested_local
    (B : Labels r m s t o i)
    (S : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (E : Fin (b-s) ⊕ Fin d ≃ Fin m) (U : Fin u ↪ Fin m) (V : Fin v ↪ Fin d)
    (w : ℕ) (J : Index u v o i ≃ Fin (b-t))
    (hSD : ∀ j k,outPart S j≠outPart D k)
    (seed : Matrix (Fin m) (Fin (b-s)) ℂ)
    (hc : LinearIndependent ℂ (nestedCoeff w E U V seed)) :
    ∃ p : RawVar r b→ℂ,
      (frozenNestedMatrix B S D E U V w J).map (eval p)=1 ∧
      (pivotBlock S ((markRows (b:=b) B.successor).map (eval p))).det≠0 ∧
      (pivotBlock D ((markRows (b:=b) B.receiver).map (eval p))).det=1 := by
  obtain ⟨Hraw,Y,O,hH,hY,hR,hO,hI⟩ := nested_axes_frozen_reserved_successor S D hSD
    B.reserved seed (nestedCoeff w E U V) hc J
  let A : Fin m ⊕ (Fin s ⊕ (Fin t ⊕ Fin o)) → Fin r :=
    Sum.elim B.donor (Sum.elim B.successor (Sum.elim B.receiver B.ordinary))
  let X : Fin m ⊕ (Fin s ⊕ (Fin t ⊕ Fin o)) → Coords b :=
    Sum.elim Y (Sum.elim Hraw (Sum.elim (coordHead (b:=b) (s:=t) D) O))
  let y := scatterRaw A X
  let p : RawVar r b→ℂ := fun x => y x.1 x.2
  let H := literalHeadQuotient (b:=b) (s:=s) S Hraw
  let F := literalHeadQuotient (b:=b) (s:=t) D (coordHead (b:=b) (s:=t) D)
  have hs (j : Fin s) : y (B.successor j)=Hraw j :=
    scatterRaw_at A X B.distinct (.inr (.inl j))
  have hf (j : Fin t) : y (B.receiver j)=coordHead (b:=b) (s:=t) D j :=
    scatterRaw_at A X B.distinct (.inr (.inr (.inl j)))
  have hy (j : Fin m) : y (B.donor j)=Y j :=
    scatterRaw_at A X B.distinct (.inl j)
  have ho (j : Fin o) : y (B.ordinary j)=O j :=
    scatterRaw_at A X B.distinct (.inr (.inr (.inr j)))
  have hsm : labels y B.successor=Hraw := Matrix.ext fun j k => congrFun (hs j) k
  have hfm : labels y B.receiver=coordHead (b:=b) (s:=t) D := Matrix.ext fun j k => congrFun (hf j) k
  have hym : labels y B.donor=Y := Matrix.ext fun j k => congrFun (hy j) k
  have hF : (polyHead (b:=b) (s:=t) D (markRows B.receiver)).map (eval p)=F := by
    rw [eval_polyHead,evalMarkRows,hfm]
  have hv (j : Index u v o i) : vecMul (fun k => eval p (nestedRow B S E U V w j k)) F=axis (J j) := by
    rw [eval_nestedRow]
    rcases j with j|(j|j)
    · change vecMul (vecMul (nestedCoeff w E U V (labels y B.donor*
        literalHeadQuotient (b:=b) (s:=s) S (labels y B.successor)) j) (labels y B.donor)) F=_
      rw [hym,hsm]
      exact hR j
    · change vecMul (y (B.ordinary j)) F=_
      rw [ho]
      exact hO j
    · change vecMul (y (B.successor (B.reserved j))) F=_
      rw [hs]
      exact hI j
  refine ⟨p,Matrix.ext fun k j => ?_,?_,?_⟩
  · let q : Fin b→P r b := nestedRow B S E U V w (J.symm j)
    let G : Matrix (Fin b) (Fin (b-t)) (P r b) := polyHead (b:=b) (s:=t) D (markRows B.receiver)
    change eval p (vecMul q G k)=(1 : Matrix (Fin (b-t)) (Fin (b-t)) ℂ) k j
    have he : eval p (vecMul q G k)=vecMul (eval p ∘ q) (G.map (eval p)) k :=
      congrFun (map_vecMul_cleared (I:=Fin b) (J:=Fin (b-t)) (eval p) q G) k
    have hj : vecMul (eval p ∘ q) (G.map (eval p))=axis j := by
      change vecMul (fun k => eval p (nestedRow B S E U V w (J.symm j) k))
        ((polyHead (b:=b) (s:=t) D (markRows B.receiver)).map (eval p))=_
      rw [hF,hv,Equiv.apply_symm_apply]
    rw [he,hj]
    simp [axis,Matrix.one_apply,eq_comm]
  · rw [evalMarkRows,hsm]
    exact hH
  · rw [evalMarkRows,hfm,coordHead_pivot,Matrix.det_one]

#print axioms eval_nestedRow
#print axioms frozen_nested_local
end
end RectangularH3.SmallWide.Split172
