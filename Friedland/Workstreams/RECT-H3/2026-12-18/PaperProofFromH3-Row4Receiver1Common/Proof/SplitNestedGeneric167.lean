import SplitOneDonor162
import SplitPilotNestedPoly2527_164

namespace RectangularH3.SmallWide.Split167
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split161 RectangularH3.SmallWide.Split162
noncomputable section

abbrev P := MvPolynomial (RawVar 593 66) ℂ
abbrev Rec := Fin 40 ⊕ Fin 26 ≃ Fin 66

structure Labels (s n : ℕ) where
  own : Fin 40 ↪ Fin 593
  successor : Fin s ↪ Fin 593
  recv : Fin 40 ↪ Fin 593
  completion : Fin n ↪ Fin 593
  disjoint : Function.Injective (Sum.elim own (Sum.elim successor (Sum.elim recv completion)))

abbrev Index (u v n : ℕ) := (Fin u ⊕ Fin v) ⊕ Fin n

def coeff {s d u v : ℕ} (w : ℕ) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d)
    (X : Matrix (Fin 40) (Fin (66-s)) ℂ) : Fin u ⊕ Fin v → Fin 40 → ℂ :=
  Sum.elim (fun j => Pi.single (U j) 1)
    (fun j => coreMask w (donorFrame E X (V j)))

def literal {s d u v n : ℕ} (B : Labels s n)
    (S : Fin s ⊕ Fin (66-s) ≃ Fin 66) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (w : ℕ) :
    Index u v n → Fin 66 → P
  | .inl (.inl i) => markRows B.own (U i)
  | .inl (.inr i) => vecMul (fun j =>
      if j.val<w then donorFrame E
        (markRows B.own * polyHead (b:=66) S (markRows B.successor)) (V i) j else 0)
      (markRows B.own)
  | .inr i => rawPoly (B.completion i)

def nestedMatrix {s d u v n : ℕ} (B : Labels s n) (R : Rec)
    (S : Fin s ⊕ Fin (66-s) ≃ Fin 66) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (w : ℕ)
    (J : Index u v n ≃ Fin 26) : Matrix (Fin 26) (Fin 26) P := fun i j =>
  vecMul (literal B S E U V w (J.symm j)) (polyHead (b:=66) R (markRows B.recv)) i

theorem read_marks {n : ℕ} (B : Fin n→Fin 593)
    (y : ListOf 593 66) :
    (markRows (b:=66) B).map (eval (fun x => y x.1 x.2))=labels y B := by
  ext i j
  change eval (fun x : RawVar 593 66 => y x.1 x.2) (rawPoly (B i) j)=y (B i) j
  simp only [rawPoly,eval_X]

theorem eval_literal {s d u v n : ℕ} (B : Labels s n)
    (S : Fin s ⊕ Fin (66-s) ≃ Fin 66) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (w : ℕ) (y : ListOf 593 66) (j : Index u v n) :
    (fun i => eval (fun x => y x.1 x.2) (literal B S E U V w j i)) =
      match j with
      | .inl h => vecMul (coeff w E U V
          (labels y B.own * literalHeadQuotient S (labels y B.successor)) h) (labels y B.own)
      | .inr h => y (B.completion h) := by
  let p : RawVar 593 66→ℂ := fun x => y x.1 x.2
  rcases j with (h|h)|h
  · funext i
    change eval p (rawPoly (B.own (U h)) i) =
      vecMul (Pi.single (U h) 1) (labels y B.own) i
    rw [Matrix.single_one_vecMul]
    simp only [rawPoly,eval_X]; rfl
  · let A := markRows B.own*polyHead (b:=66) S (markRows B.successor)
    change eval p ∘ (vecMul (fun j : Fin 40 => if j.val<w then donorFrame E A (V h) j else 0)
      (markRows B.own)) = vecMul (coreMask w (donorFrame E
        (labels y B.own*literalHeadQuotient S (labels y B.successor)) (V h))) (labels y B.own)
    rw [map_vecMul_cleared,read_marks]
    have hA : A.map (eval p) = labels y B.own*literalHeadQuotient S (labels y B.successor) := by
      unfold A
      rw [Matrix.map_mul,eval_polyHead,read_marks,read_marks]
    have ha : (donorFrame E A).map (eval p) =
        donorFrame E (labels y B.own*literalHeadQuotient S (labels y B.successor)) := by
      rw [map_donorFrame,hA]
    congr 1
    funext j
    change eval p (if j.val<w then donorFrame E A (V h) j else 0)=_
    by_cases hj : j.val<w
    · rw [if_pos hj]
      exact (congrFun (congrFun ha (V h)) j).trans (by simp [coreMask,hj])
    · rw [if_neg hj,map_zero]
      simp [coreMask,hj]
  · funext i
    change eval p (rawPoly (B.completion h) i)=_
    simp only [rawPoly,eval_X]; rfl

private def scatter {I : Type*} (l : I → Fin 593) (X : I → Coords 66) : ListOf 593 66 := by
  classical
  exact fun i => if h : ∃ a,l a=i then X (Classical.choose h) else 0

private theorem scatter_at {I : Type*} (l : I → Fin 593) (X : I → Coords 66)
    (h : Function.Injective l) (i : I) : scatter l X (l i)=X i := by
  have he : ∃ a,l a=l i := ⟨i,rfl⟩
  have hi : Classical.choose he=i := h (Classical.choose_spec he)
  simp only [scatter,dif_pos he,hi]

set_option maxRecDepth 4000 in
/-- All actual rows of one nested seat use the same literal raw
polynomial. The fixed seed merely witnesses a nonzero determinant;
it is not assumed at the final common raw point. -/
theorem nested_local {s d u v n : ℕ} (B : Labels s n) (R : Rec)
    (S : Fin s ⊕ Fin (66-s) ≃ Fin 66) (E : Fin (66-s) ⊕ Fin d ≃ Fin 40)
    (U : Fin u ↪ Fin 40) (V : Fin v ↪ Fin d) (w : ℕ)
    (J : Index u v n ≃ Fin 26)
    (hSR : ∀ i j, outPart S i≠outPart R j)
    (seed : Matrix (Fin 40) (Fin (66-s)) ℂ)
    (hc : LinearIndependent ℂ (coeff w E U V seed)) :
    ∃ p : RawVar 593 66 → ℂ, (nestedMatrix B R S E U V w J).map (eval p)=1 := by
  let H := literalHeadQuotient S (coordHead (b:=66) (s:=s) S)
  let F := literalHeadQuotient R (coordHead (b:=66) (s:=40) R)
  obtain ⟨Y,O,hY,hR,hO⟩ := one_donor_projected_axes H F
    (two_coordinate_quotients_onto (b:=66) (s:=s) (t:=40) S R hSR)
      seed (coeff w E U V) hc J
  let A := Sum.elim B.own (Sum.elim B.successor (Sum.elim B.recv B.completion))
  let X : Fin 40 ⊕ (Fin s ⊕ (Fin 40 ⊕ Fin n)) → Coords 66 :=
    Sum.elim Y (Sum.elim (coordHead S) (Sum.elim (coordHead (b:=66) (s:=40) R) O))
  let y := scatter A X
  let p : RawVar 593 66 → ℂ := fun x => y x.1 x.2
  have hh (i : Fin s) : y (B.successor i)=coordHead S i :=
    scatter_at A X B.disjoint (.inr (.inl i))
  have hf (i : Fin 40) : y (B.recv i)=coordHead (b:=66) (s:=40) R i :=
    scatter_at A X B.disjoint (.inr (.inr (.inl i)))
  have hy (i : Fin 40) : y (B.own i)=Y i :=
    scatter_at A X B.disjoint (.inl i)
  have ho (i : Fin n) : y (B.completion i)=O i :=
    scatter_at A X B.disjoint (.inr (.inr (.inr i)))
  have hhm : labels y B.successor=coordHead S := Matrix.ext fun i j => congrFun (hh i) j
  have hfm : labels y B.recv=coordHead (b:=66) (s:=40) R := Matrix.ext fun i j => congrFun (hf i) j
  have hym : labels y B.own=Y := Matrix.ext fun i j => congrFun (hy i) j
  have hF : (polyHead (b:=66) R (markRows B.recv)).map (eval p)=F := by
    rw [eval_polyHead,read_marks,hfm]
  have hv (j : Index u v n) : vecMul (fun i => eval p (literal B S E U V w j i)) F=axis (J j) := by
    rw [eval_literal]
    rcases j with j|j
    · change vecMul (vecMul (coeff w E U V (labels y B.own*
        literalHeadQuotient S (labels y B.successor)) j) (labels y B.own)) F=_
      rw [hym,hhm]
      exact hR j
    · change vecMul (y (B.completion j)) F=_
      rw [ho]
      exact hO j
  refine ⟨p,Matrix.ext fun i j => ?_⟩
  let q : Fin 66 → P := literal B S E U V w (J.symm j)
  let G : Matrix (Fin 66) (Fin 26) P := polyHead (b:=66) R (markRows B.recv)
  change eval p (vecMul q G i)=(1:Matrix (Fin 26) (Fin 26) ℂ) i j
  have he : eval p (vecMul q G i)=vecMul (eval p ∘ q) (G.map (eval p)) i :=
    congrFun (map_vecMul_cleared (I:=Fin 66) (J:=Fin 26) (eval p) q G) i
  have hj : vecMul (eval p ∘ q) (G.map (eval p))=axis j := by
    change vecMul (fun i => eval p (literal B S E U V w (J.symm j) i))
      ((polyHead (b:=66) R (markRows B.recv)).map (eval p))=_
    rw [hF,hv,Equiv.apply_symm_apply]
  rw [he,hj]
  simp [axis,Matrix.one_apply,eq_comm]

#print axioms nested_local
end
end RectangularH3.SmallWide.Split167
