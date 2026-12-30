import SelectedActualFlexibleV4Core2039

/-!
SOURCE CANDIDATE: The original broad arm-preserving orbit feeds exactly
the accepted weak B2 row interface. Each private row may have its own
frozen two direction vectors; no common-dx strong alias bank asserted.
All project declarations below use the recovered original raw types.
No execution until the exact selected providers/import closure is ready.
-/
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- One true polynomial left+right arm for one owner, with direction
constants chosen independently per private record row. Build from the
literal accepted alias formula itself, not a different raw factor map. -/
def qrOwnerPoly2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ) :
    (Fin a×Fin b)→HighP2135 a b r O :=
  fun t=>show MvPolynomial (HighS2135 a b r O) ℂ from
    (show MvPolynomial (HighS2135 a b r O) ℂ from
      (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
      mark (fun _ _=>dy) (fun _=>dx)) (.inl (i,())) t)+
    (show MvPolynomial (HighS2135 a b r O) ℂ from
      (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
      mark (fun _ _=>dy) (fun _=>dx)) (.inr (.inl ((),i))) t)

/-- The actual marked cross cell is always the literal x_i⊗y_j. -/
def qrSharedPoly2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K) :
    (Fin a×Fin b)→HighP2135 a b r O :=
  (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
    mark (fun _ _=>0) (fun _=>0)) (.inr (.inr (i,j)))

/-- At the chosen physical raw evaluation this really is the general
owner arm, not just a formal family satisfying annihilation. -/
theorem qrOwnerPoly_eval2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ)
    (u:HighS2135 a b r O→ℂ) (t:Fin a×Fin b) :
    MvPolynomial.eval u (qrOwnerPoly2039 mark i dx dy t)=
      paperRawX1716 u (mark i) t.1*dy t.2+
      dx t.1*paperRawY1716 u (mark i) t.2 := by
  change MvPolynomial.eval u
    ((MvPolynomial.X (Sum.inl (Sum.inl (mark i,t.1))) : MvPolynomial (HighS2135 a b r O) ℂ)*
        MvPolynomial.C (dy t.2)+MvPolynomial.C (dx t.1)*
        MvPolynomial.X (Sum.inl (Sum.inr (mark i,t.2)))) = _
  rw [MvPolynomial.eval_add,MvPolynomial.eval_mul,MvPolynomial.eval_mul,
    MvPolynomial.eval_X,MvPolynomial.eval_C,MvPolynomial.eval_C,MvPolynomial.eval_X] <;> rfl

theorem qrSharedPoly_eval2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K) (u:HighS2135 a b r O→ℂ) (t:Fin a×Fin b) :
    MvPolynomial.eval u (qrSharedPoly2039 mark i j t)=
      paperRawX1716 u (mark i) t.1*paperRawY1716 u (mark j) t.2 := by
  change MvPolynomial.eval u
    ((MvPolynomial.X (Sum.inl (Sum.inl (mark i,t.1))) : MvPolynomial (HighS2135 a b r O) ℂ)*
       MvPolynomial.X (Sum.inl (Sum.inr (mark j,t.2)))) = _
  rw [MvPolynomial.eval_mul,MvPolynomial.eval_X,MvPolynomial.eval_X] <;> rfl

/-- Uniform annihilation at EVERY raw evaluation follows by adding the
two literal physical arm rows. No equality of frozen dx between owners
or records is required. -/
theorem qrOwnerPoly_ann2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i:K) (dx:Fin a→ℂ) (dy:Fin b→ℂ)
    (u:HighS2135 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 (O:=O) (a:=a) (b:=b) (r:=r) u (mark i)) :
    (∑ t, MvPolynomial.eval u (qrOwnerPoly2039 mark i dx dy t)*z t)=0 := by
  let C:= (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
    mark (fun _ _=>dy) (fun _=>dx)).map (MvPolynomial.eval u)
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>dy) (fun _=>dx) u i z hz
  have hL:C.mulVec z (.inl (i,()))=0 := h.1 ()
  have hR:C.mulVec z (.inr (.inl ((),i)))=0 := h.2.1 ()
  calc
    _ = C.mulVec z (.inl (i,()))+C.mulVec z (.inr (.inl ((),i))) := by
      change (∑ t, MvPolynomial.eval u
          ((high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
              mark (fun _ _=>dy) (fun _=>dx) (.inl (i,())) t : MvPolynomial (HighS2135 a b r O) ℂ)+
           (high_true_arm_alias2227 (I:=K) (B:=Unit) (R:=Unit) (O:=O)
              mark (fun _ _=>dy) (fun _=>dx) (.inr (.inl ((),i))) t : MvPolynomial (HighS2135 a b r O) ℂ))*z t)=_
      simp only [MvPolynomial.eval_add,add_mul,Finset.sum_add_distrib,C,
        Matrix.mulVec,dotProduct,Matrix.map_apply]
    _ = 0 := by rw [hL,hR,add_zero]

theorem qrSharedPoly_ann_first2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K)
    (u:HighS2135 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 (O:=O) (a:=a) (b:=b) (r:=r) u (mark i)) :
    (∑ t,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 := by
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>0) (fun _=>0) u i z hz
  simpa only [qrSharedPoly2039,Matrix.mulVec,dotProduct,Matrix.map_apply] using h.2.2.1 j

theorem qrSharedPoly_ann_second2039 {a b r:ℕ} {K O:Type}
    (mark:K→Fin r) (i j:K)
    (u:HighS2135 a b r O→ℂ) (z:(Fin a×Fin b)→ℂ)
    (hz:z∈paperRawPairK1716 (O:=O) (a:=a) (b:=b) (r:=r) u (mark j)) :
    (∑ t,MvPolynomial.eval u (qrSharedPoly2039 mark i j t)*z t)=0 := by
  have h:=high_true_arm_rows_annihilate2227 (I:=K) (B:=Unit) (R:=Unit)
    (O:=O) mark (fun _ _=>0) (fun _=>0) u j z hz
  simpa only [qrSharedPoly2039,Matrix.mulVec,dotProduct,Matrix.map_apply] using h.2.2.2 i

/-- Full original broad record: each private row has its own two
coefficients; shared off-diagonal cells remain actual literal crosses. -/
def qrFullOwnedPoly2039 {a b r:ℕ} {K R B O:Type}
    (mark:K→Fin r)
    (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ) :
    Matrix (HighRealRows2227 K R B) (Fin a×Fin b) (HighP2135 a b r O) :=
  fun row t=>match row with
    | .inl ib => qrOwnerPoly2039 mark ib.1 (dl ib.1 ib.2) (yl ib.1 ib.2) t
    | .inr (.inl ri) => qrOwnerPoly2039 mark ri.2 (dr ri.1 ri.2) (yr ri.1 ri.2) t
    | .inr (.inr ij) => qrSharedPoly2039 mark ij.val.1 ij.val.2 t

/-- The broad all-polynomial seed explicitly retains the actual radial
rank and common quotient N. This is the target to derive from the
original physical orbit; it is not asserted here for arbitrary formats. -/
def QROriginalOrbitSeed2039 {a b c r:ℕ} {K R B:Type}
    (mark:K↪Fin r) : Prop :=
  ∀ q:MvPolynomial (HighRealRows2227 K R B×Fin (a*b-r)) ℂ,q≠0→
  ∃ (dl:K→B→Fin a→ℂ) (yl:K→B→Fin b→ℂ)
    (dr:R→K→Fin a→ℂ) (yr:R→K→Fin b→ℂ)
    (v:HighS2135 a b r (Fin (r-c))→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ),
    (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r) (paperRawX1716 v) (paperRawY1716 v)).rank=r ∧
    Function.Injective N.mulVec ∧
    LinearMap.range N.mulVecLin =
      LinearMap.ker (SharedSpine.highRadial2135 (a:=a) (b:=b) (r:=r)
        (paperRawX1716 v) (paperRawY1716 v)).mulVecLin ∧
    MvPolynomial.eval (fun t=> (((qrFullOwnedPoly2039 mark dl yl dr yr).map
      (MvPolynomial.eval v))*N) t.1 t.2) q≠0

#print axioms qrOwnerPoly_eval2039
#print axioms qrSharedPoly_eval2039
#print axioms qrOwnerPoly_ann2039
#print axioms qrSharedPoly_ann_first2039
#print axioms qrSharedPoly_ann_second2039
end
end RectangularH3.PaperPencil
