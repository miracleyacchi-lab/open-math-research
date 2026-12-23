import FourV24SideMatrix1442
import FourV24WeightCorrection1442
import ContactColumns
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

/-- One original raw coordinate space for both planes. The two
ordered label embeddings only select from this single parameter list. -/
abbrev SideRaw1442 (r b c:ℕ):=Fin r ⊕ (Fin r×Fin b) ⊕ (Fin r×Fin c)
def sideRawSlope1442 {K:Type*} {r b c:ℕ} (p:SideRaw1442 r b c→K) (j:Fin r):K:=p (.inl j)
def sideRawY1442 {K:Type*} {r b c:ℕ} (p:SideRaw1442 r b c→K) (j:Fin r) (v:Fin b):K:=p (.inr (.inl (j,v)))
def sideRawZ1442 {K:Type*} {r b c:ℕ} (p:SideRaw1442 r b c→K) (j:Fin r) (i:Fin c):K:=p (.inr (.inr (j,i)))

def sideSourceY1442 {K:Type*} {r b c m:ℕ} (J:Fin m↪Fin r) (p:SideRaw1442 r b c→K):
    Matrix (Fin b) (Fin m) K := fun v i=>sideRawY1442 p (J i) v

def sideWitnessMatrix1442 {K:Type*} [CommRing K] {r b c m n D:ℕ}
    (J:Fin m↪Fin r) (H:Fin n↪Fin r) (p:SideRaw1442 r b c→K)
    (w:Fin D→Fin m→K) (u:ℕ) :=
  sideMatrix1442 (sideRawSlope1442 p∘H) (sideRawY1442 p∘H) (sideRawZ1442 p∘H)
    (sideRawSlope1442 p∘J) (sideSourceY1442 J p) (sideRawZ1442 p∘J) w u

/-- A genuine raw witness gives the identical completed-moment rank
on a principal open. The correction remains in the source Y-kernel
for every p on the full affine space, and equals the original w at
the witness. -/
theorem side_rank_generic1442 {r b c m n D:ℕ}
    (J:Fin m↪Fin r) (H:Fin n↪Fin r) (p₀:SideRaw1442 r b c→ℂ)
    (w₀:Fin D→Fin m→ℂ) (u:ℕ)
    (hY:Function.Surjective (sideSourceY1442 J p₀).mulVec)
    (hw:∀j,(sideSourceY1442 J p₀).mulVec (w₀ j)=0)
    (hRank:Function.Surjective (sideWitnessMatrix1442 J H p₀ w₀ u).mulVec) :
    Contact.Generic (fun p:SideRaw1442 r b c→ℂ=>
      ∃ w:Fin D→Fin m→ℂ, (∀j,(sideSourceY1442 J p).mulVec (w j)=0) ∧
        Function.Surjective (sideWitnessMatrix1442 J H p w u).mulVec) := by
  classical
  obtain ⟨B,hB⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp hY
  let yp:=sideSourceY1442 J (X:SideRaw1442 r b c→MvPolynomial _ ℂ)
  let wp:=fun j=>sideCorrectWeight1442 yp (B.map C) (fun i=>C (w₀ j i))
  let w:=fun (p:SideRaw1442 r b c→ℂ) j=>sideCorrectWeight1442 (sideSourceY1442 J p) B (w₀ j)
  let M:=sideWitnessMatrix1442 J H (X:SideRaw1442 r b c→MvPolynomial _ ℂ) wp u
  have hMap (p:SideRaw1442 r b c→ℂ):
      M.map (eval p)=sideWitnessMatrix1442 J H p (w p) u := by
    unfold M sideWitnessMatrix1442
    rw [sideMatrix_map1442]
    have hYp:yp.map (eval p)=sideSourceY1442 J p := by ext i j;simp [yp,sideSourceY1442,sideRawY1442,Matrix.map_apply]
    have hBp:(B.map C).map (eval p)=B := by ext i j;simp [Matrix.map_apply]
    have hWp : (fun j i=>eval p (wp j i))=w p := by
      funext j
      unfold wp w
      rw [sideCorrectWeight_map1442,hYp,hBp]
      have he:(eval p)∘(fun i=>C (w₀ j i))=w₀ j := by funext i;simp [Function.comp_apply]
      rw [he]
    have ht₁:(eval p)∘(sideRawSlope1442 X∘H)=sideRawSlope1442 p∘H := by
      funext i;simp [sideRawSlope1442]
    have ht₂:(eval p)∘(sideRawSlope1442 X∘J)=sideRawSlope1442 p∘J := by
      funext i;simp [sideRawSlope1442]
    have hy₁:(fun i v=>eval p ((sideRawY1442 X∘H) i v))=sideRawY1442 p∘H := by
      funext i v;simp [sideRawY1442]
    have hz₁:(fun i k=>eval p ((sideRawZ1442 X∘H) i k))=sideRawZ1442 p∘H := by
      funext i k;simp [sideRawZ1442]
    have hz₂:(fun i k=>eval p ((sideRawZ1442 X∘J) i k))=sideRawZ1442 p∘J := by
      funext i k;simp [sideRawZ1442]
    rw [ht₁,ht₂,hy₁,hz₁,hz₂,hYp,hWp]
  have hw₀:w p₀=w₀ := by
    funext j
    exact sideCorrectWeight_fixed1442 (sideSourceY1442 J p₀) B (w₀ j) hB (hw j)
  have hg:=Contact.generic_surjective M ⟨p₀,by rw [hMap,hw₀];exact hRank⟩
  exact hg.mono (fun p h=>⟨w p,fun j=>sideCorrectWeight_kernel1442 _ _ _,by simpa only [hMap] using h⟩)

#print axioms side_rank_generic1442
end
end RectangularH3.Four.V24
