import EvenDivisorNormalPrefix1442
import FourEpsilonReadback1405
import EvenDivisorGenericFibre1442
import FourV24WeightCorrection1442
import FourPencilBaseActual1302
namespace RectangularH3.EvenDivisor
open Matrix MvPolynomial RectangularH3.Contact RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- All marked coordinates in the actual free quotient, all its
original normal Y/Z points, and one common slope per marked point. -/
abbrev MarkedRaw1520 (m l B k:ℕ):=PCoords1302 B k⊕(NormalRaw1442 m l B⊕Fin m)

def markedRawP1520 {K:Type*} {m l B k:ℕ} (p:MarkedRaw1520 m l B k→K) :
    Matrix (Fin k) (Fin 2×Fin B) K:=fun i j=>p (.inl (i,j))
def markedRawT1520 {K:Type*} {m l B k:ℕ} (p:MarkedRaw1520 m l B k→K)
    (i:Fin m):K:=p (.inr (.inr i))
def markedRawY1520 {K:Type*} {m l B k:ℕ} (p:MarkedRaw1520 m l B k→K):
    Matrix (Fin B) (Fin m) K:=fun a i=>p (.inr (.inl (.inr (i,a))))
def markedRawZ1520 {K:Type*} {m l B k:ℕ} (p:MarkedRaw1520 m l B k→K)
    (i:Fin m)(a:Fin l):K:=p (.inr (.inl (.inl (i,a))))

/-- Ring-valued version of the accepted literal raw quotient test,
only to evaluate one polynomial on the original configuration. -/
def markedTestsRing1520 {K:Type*} [CommRing K] {D m B k l:ℕ}
    (t:Fin m→K) (ζ:Fin m→Fin l→K) (Y:Matrix (Fin B) (Fin m) K)
    (w:Fin D→Fin m→K) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) K):
    Matrix (PaperTestRows1405 D m) (Fin k×Fin l) K :=
  fun row rx=>match row.1 with
  | .inl h=>(∑ z,P rx.1 (h,z)*Y z row.2)*ζ row.2 rx.2
  | .inr j=>(∑ z,P rx.1 (0,z)*
      (∑ h,(∑ s ∈ Finset.range u,t row.2^(u-1-s)*t h^s)*Y z h*w j h))*ζ row.2 rx.2

theorem markedTestsRing_read1520 {D m B k l:ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (Y:Matrix (Fin B) (Fin m) ℂ)
    (w:Fin D→Fin m→ℂ) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) ℂ) :
    markedTestsRing1520 t ζ Y w u P=paperRawQuotientTests1405 t ζ Y w u P:=rfl

theorem markedTestsRing_map1520 {K L:Type*} [CommRing K] [CommRing L]
    {D m B k l:ℕ} (φ:K→+*L)
    (t:Fin m→K) (ζ:Fin m→Fin l→K) (Y:Matrix (Fin B) (Fin m) K)
    (w:Fin D→Fin m→K) (u:ℕ) (P:Matrix (Fin k) (Fin 2×Fin B) K):
    (markedTestsRing1520 t ζ Y w u P).map φ=
      markedTestsRing1520 (φ∘t) (fun i a=>φ (ζ i a)) (Y.map φ)
        (fun j i=>φ (w j i)) u (P.map φ) := by
  ext row rx
  rcases row with ⟨h|j,i⟩ <;>
    simp [markedTestsRing1520,Matrix.map_apply,map_sum,map_mul,map_pow]

/-- A single literal marked rank witness makes the exact selected
marked tests surjective on the same P,Y,Z,t space. Corrected weights
remain in ker Y at every specialization, and agree at the source.
No separate assumption of marked rank or of generic compatibility. -/
theorem generic_marked_selected1520 {D m B k l:ℕ} {J:Type*} [Fintype J]
    (sel:J↪PaperTestRows1405 D m) (p0:MarkedRaw1520 m l B k→ℂ)
    (w0:Fin D→Fin m→ℂ) (u:ℕ)
    (ht0:Function.Injective (markedRawT1520 p0))
    (hY:Function.Surjective (markedRawY1520 p0).mulVec)
    (hw:∀j,(markedRawY1520 p0).mulVec (w0 j)=0)
    (hRank:Function.Surjective ((paperRawQuotientTests1405
      (markedRawT1520 p0) (markedRawZ1520 p0) (markedRawY1520 p0) w0 u (markedRawP1520 p0)).submatrix sel id).mulVec) :
    Generic (fun p:MarkedRaw1520 m l B k→ℂ=>
      Function.Injective (markedRawT1520 p) ∧ Function.Surjective (markedRawY1520 p).mulVec ∧
      ∃ w:Fin D→Fin m→ℂ,(∀j,(markedRawY1520 p).mulVec (w j)=0) ∧
      Function.Surjective ((paperRawQuotientTests1405
        (markedRawT1520 p) (markedRawZ1520 p) (markedRawY1520 p) w u (markedRawP1520 p)).submatrix sel id).mulVec) := by
  classical
  obtain ⟨B0,hB0⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp hY
  let Yp:=markedRawY1520 (X:MarkedRaw1520 m l B k→MvPolynomial _ ℂ)
  let wp:=fun j=>sideCorrectWeight1442 Yp (B0.map C) (fun i=>C (w0 j i))
  let w:=fun (p:MarkedRaw1520 m l B k→ℂ) j=>sideCorrectWeight1442 (markedRawY1520 p) B0 (w0 j)
  let M:Matrix J (Fin k×Fin l) (MvPolynomial _ ℂ):=
    (markedTestsRing1520 (markedRawT1520 X) (markedRawZ1520 X) Yp wp u (markedRawP1520 X)).submatrix sel id
  have hMap (p:MarkedRaw1520 m l B k→ℂ):
      M.map (eval p)=(paperRawQuotientTests1405 (markedRawT1520 p) (markedRawZ1520 p)
        (markedRawY1520 p) (w p) u (markedRawP1520 p)).submatrix sel id := by
    change ((markedTestsRing1520 (markedRawT1520 X) (markedRawZ1520 X) Yp wp u (markedRawP1520 X)).map (eval p)).submatrix sel id=_
    rw [markedTestsRing_map1520]
    have hYp:Yp.map (eval p)=markedRawY1520 p:=by ext i j;simp [Yp,markedRawY1520,Matrix.map_apply]
    have hBp:(B0.map C).map (eval p)=B0:=by ext i j;simp [Matrix.map_apply]
    have hWp:(fun j i=>eval p (wp j i))=w p:=by
      funext j
      unfold wp w
      rw [sideCorrectWeight_map1442,hYp,hBp]
      have he:(eval p)∘(fun i=>C (w0 j i))=w0 j:=by funext i;simp [Function.comp_apply]
      rw [he]
    have ht:(eval p)∘markedRawT1520 X=markedRawT1520 p:=by funext i;simp [markedRawT1520]
    have hz:(fun i a=>eval p (markedRawZ1520 X i a))=markedRawZ1520 p:=by funext i a;simp [markedRawZ1520]
    have hP:(markedRawP1520 X).map (eval p)=markedRawP1520 p:=by ext i j;simp [markedRawP1520,Matrix.map_apply]
    rw [hYp,hWp,ht,hz,hP,markedTestsRing_read1520]
  have hw0:w p0=w0:=by
    funext j;exact sideCorrectWeight_fixed1442 (markedRawY1520 p0) B0 (w0 j) hB0 (hw j)
  have hGen:=Contact.generic_surjective M ⟨p0,by rw [hMap,hw0];exact hRank⟩
  have hYGen:Generic (fun p:MarkedRaw1520 m l B k→ℂ=>Function.Surjective (markedRawY1520 p).mulVec) := by
    have hEval (p:MarkedRaw1520 m l B k→ℂ):Yp.map (eval p)=markedRawY1520 p:=by
      ext i j
      simp [Yp,markedRawY1520,Matrix.map_apply]
    exact (Contact.generic_surjective Yp ⟨p0,by rw [hEval];exact hY⟩).mono
      (fun p h=>by rw [hEval] at h;exact h)
  let Pair:={ij:Fin m×Fin m // ij.1≠ij.2}
  have hSlope (ij:Pair):Generic (fun p:MarkedRaw1520 m l B k→ℂ=>
      markedRawT1520 p ij.val.1≠markedRawT1520 p ij.val.2) := by
    let f:MvPolynomial (MarkedRaw1520 m l B k) ℂ:=X (.inr (.inr ij.val.1))-X (.inr (.inr ij.val.2))
    have h0:eval p0 f≠0:=by
      simp only [f,map_sub,eval_X]
      exact sub_ne_zero.mpr (fun h=>ij.property (ht0 h))
    refine ⟨f,fun h=>h0 (by rw [h,map_zero]),?_⟩
    intro p hp
    exact sub_ne_zero.mp (by simpa only [f,map_sub,eval_X,markedRawT1520] using hp)
  have hTGen:Generic (fun p:MarkedRaw1520 m l B k→ℂ=>Function.Injective (markedRawT1520 p)) :=
    (generic_forall hSlope).mono (fun p h i j he=>by by_contra hn;exact h ⟨(i,j),hn⟩ he)
  exact (hTGen.and (hYGen.and hGen)).mono
    (fun p h=>⟨h.1,h.2.1,w p,fun j=>sideCorrectWeight_kernel1442 _ _ _,by simpa only [hMap] using h.2.2⟩)

#print axioms generic_marked_selected1520
end
end RectangularH3.EvenDivisor
