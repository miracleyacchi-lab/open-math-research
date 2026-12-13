import ResearchVerification.Friedland.RectH2.AdjacentCross
import ResearchVerification.Friedland.RectH2.PartialTangent
import ResearchVerification.Friedland.CompactModularElimination

/-! Literal seeds D3 and X32 of the pinned original adjacent-width
paper c8501590fc9141b0284fc1a4922fe5e88107041e, §2 and check.py.
The integer factors are exactly those from the saved NumPy generator
(seed 20291513 and 20291609, respectively). Only selected columns and
pivot swaps are stored. The old compact checker verifies the true
integer minors; a modular computation is not accepted as an axiom. -/
namespace ResearchVerification.Friedland.RectH2.AdjacentSeeds

open Matrix AdjacentCross
open scoped BigOperators

private def rowD (i : Fin 36) : Fin 3 × Fin 3 × Fin 4 :=
  (⟨i.val/12,by have hi := i.isLt; omega⟩,
    ⟨i.val/4%3,by omega⟩,⟨i.val%4,by omega⟩)

private theorem rowD_surjective : Function.Surjective rowD := by
  rintro ⟨i,j,k⟩
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  refine ⟨⟨12*i.val+4*j.val+k.val,by omega⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (12*i.val+4*j.val+k.val)/12=i.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (12*i.val+4*j.val+k.val)/4%3=j.val
      omega
    · apply Fin.ext
      change (12*i.val+4*j.val+k.val)%4=k.val
      omega

private def rowX (i : Fin 18) : Fin 3 × Fin 3 × Fin 2 :=
  (⟨i.val/6,by have hi := i.isLt; omega⟩,
    ⟨i.val/2%3,by omega⟩,⟨i.val%2,by omega⟩)

private theorem rowX_surjective : Function.Surjective rowX := by
  rintro ⟨i,j,k⟩
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  refine ⟨⟨6*i.val+2*j.val+k.val,by omega⟩,?_⟩
  apply Prod.ext
  · apply Fin.ext
    change (6*i.val+2*j.val+k.val)/6=i.val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change (6*i.val+2*j.val+k.val)/2%3=j.val
      omega
    · apply Fin.ext
      change (6*i.val+2*j.val+k.val)%2=k.val
      omega

private theorem surjective_of_rows {Q U : Type} [Fintype U] {n : ℕ}
    (row : Fin n → Q) (hr : Function.Surjective row)
    (A : Matrix Q U ℤ)
    (hs : Function.Surjective
      ((A.submatrix row id).map (Int.castRingHom ℂ)).mulVec) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  intro T
  obtain ⟨v,hv⟩ := hs (T ∘ row)
  refine ⟨v,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := hr q
  exact congrFun hv i

private theorem cast_tangent {I J K R : Type}
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (own : R → Bool) (x : R → I → ℤ) (y : R → J → ℤ)
    (z : R → K → ℤ) :
    (PartialTangent.matrix own x y z).map (Int.castRingHom ℂ) =
      PartialTangent.matrix own (fun t i => (x t i:ℂ))
        (fun t j => (y t j:ℂ)) (fun t k => (z t k:ℂ)) := by
  ext q c
  rcases c with ⟨t,i|j|k⟩ <;>
    simp only [Matrix.map_apply,PartialTangent.matrix] <;> split <;> simp

private theorem cast_cross {I J K R S : Type}
    [DecidableEq J] [DecidableEq K]
    (x : R → I → ℤ) (y : R → J → ℤ) (x' : S → I → ℤ)
    (z : S → K → ℤ) :
    (crossMatrix x y x' z).map (Int.castRingHom ℂ) =
      crossMatrix (fun t i => (x t i:ℂ)) (fun t j => (y t j:ℂ))
        (fun t i => (x' t i:ℂ)) (fun t k => (z t k:ℂ)) := by
  ext q c
  rcases c with ⟨t,k⟩|⟨t,j⟩
  · by_cases hk : k=q.2.2 <;> simp [crossMatrix,hk]
  · by_cases hj : j=q.2.1 <;> simp [crossMatrix,hj]

private def dX : Fin 5 → Fin 3 → ℤ :=
  ![![5,5,5],![1,2,6],![4,9,6],![2,4,9],![7,0,10]]
private def dY : Fin 5 → Fin 3 → ℤ :=
  ![![2,3,4],![6,1,0],![6,1,0],![5,5,0],![4,10,5]]
private def dZ : Fin 5 → Fin 4 → ℤ :=
  ![![1,0,10,6],![4,10,3,6],![4,6,5,7],![10,0,10,3],![2,4,5,8]]

private def dA :=
  PartialTangent.matrix (fun _ : Fin 5 => true) dX dY dZ

private def dcol : Fin 36 →
    PartialTangent.Col (Fin 3) (Fin 3) (Fin 4) (Fin 5) :=
  ![(0,.inl 0),(0,.inl 1),(0,.inl 2),(0,.inr (.inl 0)),
    (0,.inr (.inl 1)),(0,.inr (.inr 0)),(0,.inr (.inr 1)),(0,.inr (.inr 2)),
    (1,.inl 0),(1,.inl 1),(1,.inl 2),(1,.inr (.inl 0)),
    (1,.inr (.inl 2)),(1,.inr (.inr 0)),(1,.inr (.inr 1)),(1,.inr (.inr 2)),
    (2,.inl 0),(2,.inl 1),(2,.inr (.inl 0)),(2,.inr (.inl 2)),
    (2,.inr (.inr 0)),(2,.inr (.inr 1)),(3,.inl 0),(3,.inl 1),
    (3,.inl 2),(3,.inr (.inl 0)),(3,.inr (.inl 2)),(3,.inr (.inr 0)),
    (3,.inr (.inr 1)),(3,.inr (.inr 2)),(4,.inl 0),(4,.inl 1),
    (4,.inl 2),(4,.inr (.inl 0)),(4,.inr (.inr 0)),(4,.inr (.inr 1))]

private def dtrace : List (Fin 36 × Fin 36) :=
  [(0,0),(1,12),(2,24),(3,4),(4,8),(5,6),(6,6),(7,7),
    (8,8),(9,13),(10,25),(11,11),(12,16),(13,13),(14,14),(15,17),
    (16,17),(17,26),(18,18),(19,20),(20,20),(21,28),(22,22),(23,23),
    (24,27),(25,30),(26,27),(27,27),(28,28),(29,29),(30,30),(31,31),
    (32,32),(33,33),(34,34),(35,35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dcheck :
    CompactModularElimination.check
      (CompactModularElimination.ofMatrix
        ((dA.submatrix rowD id).submatrix id dcol)) dtrace=true := by
  decide +kernel

/-- D3 is the actual full tangent for the original (3,3,4;5) seed. -/
theorem triple_diagonal : ActualSpan (Fin 3) (Fin 3) (Fin 4) (Fin 5) := by
  have hs := CompactModularElimination.selected_surjective
    (dA.submatrix rowD id) dcol dtrace dcheck
  have hfull := surjective_of_rows rowD rowD_surjective dA hs
  unfold dA at hfull
  rw [cast_tangent] at hfull
  have h := (PartialTangent.at_iff_surjective (fun _ : Fin 5 => true)
    (fun t i => (dX t i:ℂ)) (fun t j => (dY t j:ℂ))
    (fun t k => (dZ t k:ℂ))).mpr hfull
  refine ⟨(fun t i => (dX t i:ℂ)),(fun t j => (dY t j:ℂ)),
    (fun t k => (dZ t k:ℂ)),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := h T
  refine ⟨u,v,w,?_⟩
  intro i j k
  simpa only [if_true] using ht i j k

private def cX : Fin 5 → Fin 3 → ℤ :=
  ![![10,1,8],![1,6,1],![10,8,7],![5,6,3],![8,6,3]]
private def cY : Fin 5 → Fin 3 → ℤ :=
  ![![0,6,7],![0,3,8],![5,0,0],![1,6,6],![4,0,1]]
private def cX' : Fin 3 → Fin 3 → ℤ :=
  ![![7,0,3],![6,1,4],![9,3,1]]
private def cZ : Fin 3 → Fin 2 → ℤ :=
  ![![3,8],![8,6],![10,1]]

private def cA := crossMatrix cX cY cX' cZ

private def ccol : Fin 18 → CrossCol (Fin 3) (Fin 2) (Fin 5) (Fin 3) :=
  ![.inl (0,0),.inl (0,1),.inl (1,0),.inl (1,1),.inl (2,0),
    .inl (2,1),.inl (3,0),.inl (3,1),.inl (4,0),.inl (4,1),
    .inr (0,0),.inr (0,1),.inr (0,2),.inr (1,0),.inr (1,1),
    .inr (1,2),.inr (2,0),.inr (2,1)]

private def ctrace : List (Fin 18 × Fin 18) :=
  [(0,2),(1,3),(2,4),(3,5),(4,4),(5,5),(6,6),(7,7),
    (8,8),(9,9),(10,10),(11,12),(12,14),(13,13),(14,14),(15,15),
    (16,16),(17,17)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ccheck :
    CompactModularElimination.check
      (CompactModularElimination.ofMatrix
        ((cA.submatrix rowX id).submatrix id ccol)) ctrace=true := by
  decide +kernel

/-- X32 is the actual pair of original C/B arm families for the
(3,3,2;5,3) cross seed. -/
theorem triple_plane_cross :
    CrossSpan (Fin 3) (Fin 3) (Fin 2) (Fin 5) (Fin 3) := by
  have hs := CompactModularElimination.selected_surjective
    (cA.submatrix rowX id) ccol ctrace ccheck
  have hfull := surjective_of_rows rowX rowX_surjective cA hs
  unfold cA at hfull
  rw [cast_cross] at hfull
  exact ⟨_,_,_,_,hfull⟩

#print axioms triple_diagonal
#print axioms triple_plane_cross
end ResearchVerification.Friedland.RectH2.AdjacentSeeds
