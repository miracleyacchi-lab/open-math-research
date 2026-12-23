import FourPencilFinActual1302
namespace RectangularH3.Four.V24
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section

def pencilBlock1405 {K:Type*} {b k:ℕ} (P:Matrix (Fin k) (Fin 2×Fin b) K) (h:Fin 2) : Matrix (Fin k) (Fin b) K := fun i j=>P i (h,j)

/-- The receiver's y-span is forced on a single additional open condition
on the very same quotient P. If P₂ surjects, projection of ker P to the
first B coordinates is onto; the literal pair list has first factor
(1,s), hence its y list spans B. -/
theorem pair_frame_receiver_span1405 {b k n:ℕ}
    (P:Matrix (Fin k) (Fin 2×Fin b) ℂ) (s:Fin n→ℂ) (y:Fin n→Fin b→ℂ)
    (hP₂:Function.Surjective (pencilBlock1405 P 1).mulVec)
    (hKer:LinearMap.range (pairMatrix1302 s y).mulVecLin=LinearMap.ker P.mulVecLin) :
    Function.Surjective (Matrix.of (fun v i=>y i v)).mulVec := by
  intro u
  obtain ⟨v,hv⟩:=hP₂ (-((pencilBlock1405 P 0).mulVec u))
  let z:Fin 2×Fin b→ℂ:=fun p=>if p.1=0 then u p.2 else v p.2
  have hz : z∈LinearMap.ker P.mulVecLin := by
    change P.mulVec z=0
    funext i
    change (∑ p:Fin 2×Fin b,P i p*z p)=0
    rw [Fintype.sum_prod_type,Fin.sum_univ_two]
    simp only [z,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false]
    change ((pencilBlock1405 P 0).mulVec u) i+((pencilBlock1405 P 1).mulVec v) i=0
    rw [hv,Pi.neg_apply,add_neg_cancel]
  rw [←hKer] at hz
  obtain ⟨w,hw⟩:=hz
  refine ⟨w,?_⟩
  funext j
  have hh:=congrFun hw (0,j)
  change (∑ i:Fin n,pairMatrix1302 s y (0,j) i*w i)=z (0,j) at hh
  simpa [pairMatrix1302,z,Matrix.mulVec,dotProduct] using hh

/-- P₂ onto is a genuine nonempty polynomial open on the full original
quotient coordinate space. The witness is the rectangular identity block. -/
theorem pencil_second_block_generic1405 {b k:ℕ} (h:k≤b) :
    Contact.Generic (fun p:PCoords1302 b k→ℂ=>Function.Surjective (pencilBlock1405 (rawP1302 p) 1).mulVec) := by
  classical
  let M:=pencilBlock1405 (polyP1302 b k) 1
  have hEval (p:PCoords1302 b k→ℂ):M.map (eval p)=pencilBlock1405 (rawP1302 p) 1 := by
    ext i j;simp [M,pencilBlock1405,polyP1302,rawP1302,Matrix.map_apply]
  let E:Fin k↪Fin b:=Fin.castLEEmb h
  let p:PCoords1302 b k→ℂ:=fun ⟨i,(a,j)⟩=>if j=E i then 1 else 0
  have hP : Function.Surjective (M.map (eval p)).mulVec := by
    rw [hEval]
    intro u
    refine ⟨seatVec1225 E u,?_⟩
    rw [mulVec_seat1225]
    have hI:(pencilBlock1405 (rawP1302 p) 1).submatrix id E=1 := by
      ext i j
      simp [pencilBlock1405,rawP1302,p,Matrix.one_apply,E.injective.eq_iff,eq_comm]
    rw [hI,Matrix.one_mulVec]
  exact (Contact.generic_surjective M ⟨p,hP⟩).mono (fun p h=>by simpa only [hEval] using h)

#print axioms pair_frame_receiver_span1405
#print axioms pencil_second_block_generic1405
end
end RectangularH3.Four.V24
