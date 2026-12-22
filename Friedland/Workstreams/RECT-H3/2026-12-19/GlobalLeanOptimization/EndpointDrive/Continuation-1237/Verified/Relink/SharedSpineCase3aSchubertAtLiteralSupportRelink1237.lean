import SharedSpineCase3aSchubertRawToNative
import SharedSpineActualContactSchubertCount
import SharedSpineActualCase3aSupportDimension

/- The literal support proof only consumes the retained Schubert and support interfaces.
   Explicit alternative module, kept separate from original exact-byte recovery. -/

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

set_option maxHeartbeats 1800000 in
/-- The original raw fixed-P frame and its original conormal supply the numerical Schubert bound.
The only reach required is for the indicated polynomial on the literal frames; no
density or generic Grassmannian input is assumed. -/
theorem actual_case3a_schubert_at_literal_support
    {a b c r k E p H w m j s B L : ℕ} {I : Type} [Fintype I]
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (bU : ∀ i, Basis I ℂ (rawPairZeroChart (pa i) (pb i)))
    (hE : E = p+H) (hps : p=w+s) (hB : s+B+L=E) (hL : L=w+m+j)
    (reach : ∀ Q : MvPolynomial (Fin k × Fin E × (Fin s ⊕ Fin B)) ℂ, Q ≠ 0 →
      ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
        (N : RawIndex a b c → ℂ) (marks : Fin k → Fin r)
        (A : Fin k → Matrix (Fin a × Fin b) (Fin s ⊕ Fin B) ℂ)
        (C : Matrix (Fin E) (Fin a × Fin b) ℂ),
        (∀ i, x i (pa i) ≠ 0 ∧ y i (pb i) ≠ 0) ∧
        originalNormalMatrix x y z *ᵥ N = 0 ∧
        finrank ℂ (LinearMap.range (rawNormal N)) = p ∧
        finrank ℂ (Pair a b ⧸ radialSpan x y) = E ∧
        (∀ i, finrank ℂ (LinearMap.range (((radialSpan x y).mkQ.comp
          (pairDLinear (x i) (y i))).comp (rawPairZeroChart (pa i) (pb i)).subtype)) = L) ∧
        (∀ i, (actual_static_support_restriction N (x i) (y i) (fun t => (bU i t).val)).rank = w) ∧
        (∀ i, LinearMap.range (A i).mulVecLin =
          LinearMap.ker (rawPairNormalConstraint x y (marks i)).mulVecLin) ∧
        eval (fun t => (C * A t.1) t.2.1 t.2.2) Q ≠ 0) :
    k*(m+j)*s ≤ p*H := by
  apply schubert_count_from_same_support_readback (K := ℂ) (b := B) (L := L) (w := w)
    (by omega : E=H+p) (by omega : p=s+w) (by omega : w+H=B+L) hL
  intro Q hQ
  obtain ⟨x,y,z,N,marks,A,C,hxy,hN,hp,hEd,hpair,hw,hA,hCQ⟩ := reach Q hQ
  let R := radialSpan x y
  let U i := rawPairZeroChart (pa i) (pb i)
  let V i := LinearMap.range ((R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
  obtain ⟨T,hT,_,hTp⟩ := actual_raw_normal_tensor_quotient x y z N hN
  have hTp' := hTp.trans hp
  obtain ⟨e,A',hA',hQ'⟩ := actual_case3a_schubert_raw_to_native x y marks A C Q
    (by simpa only [Fintype.card_fin] using hEd) hA hCQ
  have hMap (i : Fin r) : (LinearMap.range (pairDLinear (x i) (y i))).map R.mkQ = V i := by
    apply le_antisymm
    · rintro _ ⟨_,⟨d,rfl⟩,rfl⟩
      obtain ⟨u,v,hu,hv,h⟩ := (projected_pair_tangent_iff x y i (pa i) (pb i)
        (hxy i).1 (hxy i).2 _).1 ⟨d.1,d.2,rfl⟩
      exact ⟨⟨(u,v),⟨hu,hv⟩⟩,h⟩
    · rintro _ ⟨d,rfl⟩
      exact ⟨pairDLinear (x i) (y i) d.val, ⟨d.val,rfl⟩,rfl⟩
  refine ⟨{ X := Pair a b ⧸ R
            coord := e
            frame := A'
            tangent := fun i => V (marks i)
            support := LinearMap.range (TensorProduct.curry T)
            support_dim := hTp'
            tangent_dim := fun i => hpair (marks i)
            localSupport_dim := ?_
            physical := ?_ }, hQ'⟩
  · intro i
    have hh := actual_case3a_support_dimension x y N T hT (marks i) (U (marks i))
      (bU (marks i)) hTp' (hw (marks i))
    change finrank ℂ (LinearMap.range (TensorProduct.curry T) ⊓
      (V (marks i)).dualAnnihilator : Submodule ℂ (Dual ℂ (Pair a b ⧸ R))) = s
    change finrank ℂ (LinearMap.range (TensorProduct.curry T) ⊓
      (V (marks i)).dualAnnihilator : Submodule ℂ (Dual ℂ (Pair a b ⧸ R))) + w = p at hh
    omega
  · intro i
    rw [← hMap]
    exact hA' i

#print axioms actual_case3a_schubert_at_literal_support
end RectangularH3.SharedSpine.Literal
