import FourMarkedFrameCore1405
import ProjectedTangent
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The paper's true ordinary and completed moment contact vectors on
one receiving plane, before the free quotient. -/
def sideContact1442 {R K:Type*} [Fintype R] [CommRing K]
    {D m:ℕ} (t:Fin m→K) (Y:Matrix R (Fin m) K)
    (w:Fin D→Fin m→K) (u:ℕ) : (Fin 2⊕Fin D)×Fin m→Fin 2×R→K :=
  fun row p=>match row.1 with
  | .inl h=>if p.1=h then Y p.2 row.2 else 0
  | .inr j=>if p.1=0 then ∑ h ∈ Finset.range u,
      t row.2^(u-1-h)* ∑ i:Fin m,w j i*t i^h*Y p.2 i else 0

abbrev SideCols1442 (b c n D m:ℕ) := ArmIndex 2 b c n ⊕ ((Fin 2⊕Fin D)×Fin m)

/-- Actual receiving-plane columns: target's own original tangent arms,
and source's ordinary and completed moment columns. No quotient is
introduced in the ambient matrix. -/
def sideMatrix1442 {K:Type*} [CommRing K] {b c n m D:ℕ}
    (s:Fin n→K) (y:Fin n→Fin b→K) (z:Fin n→Fin c→K)
    (t:Fin m→K) (Y:Matrix (Fin b) (Fin m) K) (Z:Fin m→Fin c→K)
    (w:Fin D→Fin m→K) (u:ℕ) :
    Matrix (Fin c×(Fin 2×Fin b)) (SideCols1442 b c n D m) K :=
  fun row col=>match col with
  | .inl a=>tangentMatrix (fun j h=>if h=0 then 1 else s j) y z (row.2.1,row.2.2,row.1) a
  | .inr a=>sideContact1442 t Y w u a row.2*Z a.2 row.1

theorem sideContact_map1442 {K L R:Type*} [CommRing K] [CommRing L] [Fintype R]
    {D m:ℕ} (f:K→+*L) (t:Fin m→K) (Y:Matrix R (Fin m) K)
    (w:Fin D→Fin m→K) (u:ℕ) (a:(Fin 2⊕Fin D)×Fin m) (p:Fin 2×R) :
    f (sideContact1442 t Y w u a p)=
      sideContact1442 (f∘t) (Y.map f) (fun j i=>f (w j i)) u a p := by
  rcases a with ⟨h|j,i⟩
  · by_cases h0:p.1=h <;> simp [sideContact1442,h0]
  · by_cases h0:p.1=0 <;> simp [sideContact1442,h0]

theorem sideMatrix_map1442 {K L:Type*} [CommRing K] [CommRing L] {b c n m D:ℕ}
    (f:K→+*L) (s:Fin n→K) (y:Fin n→Fin b→K) (z:Fin n→Fin c→K)
    (t:Fin m→K) (Y:Matrix (Fin b) (Fin m) K) (Z:Fin m→Fin c→K)
    (w:Fin D→Fin m→K) (u:ℕ) :
    (sideMatrix1442 s y z t Y Z w u).map f=
      sideMatrix1442 (f∘s) (fun i j=>f (y i j)) (fun i j=>f (z i j))
        (f∘t) (Y.map f) (fun i j=>f (Z i j)) (fun j i=>f (w j i)) u := by
  ext i (a|a)
  · simp only [sideMatrix1442,Matrix.map_apply]
    have hh:=congrFun (congrFun (tangentMatrix_map f (fun (j:Fin n) (h:Fin 2)=>if h=0 then 1 else s j) y z)
      (i.2.1,i.2.2,i.1)) a
    simpa only [Matrix.map_apply,apply_ite,map_one,Function.comp_apply] using hh
  · simp only [sideMatrix1442,Matrix.map_apply,map_mul,sideContact_map1442]

#print axioms sideContact_map1442
#print axioms sideMatrix_map1442
end
end RectangularH3.Four.V24
