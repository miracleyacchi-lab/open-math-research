import SquareNew

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack

open LiteralParameterGlue HeadCoreJointLift Matrix
variable {K : Type} [Field K] {a m q h k : ℕ}

/-- Multiply the first factor of every private point in block b by
the same diagonal matrix. The marks are literally left unchanged. -/
def scale {R : Type} [CommRing R] (D : Data R a q h k) (w : Fin q → Fin a → R) :
    Data R a q h k :=
  ⟨fun t i => match t with
      | .inl (b,r) => w b i * D.x (.inl (b,r)) i
      | .inr j => D.x (.inr j) i, D.y, D.z⟩

theorem map_scale (D : Data ℤ a q h k) (w : Fin q → Fin a → ℤ) :
    mapData (Int.castRingHom K) (scale D w) =
      scale (mapData (Int.castRingHom K) D) (fun b i => (w b i : K)) := by
  unfold mapData scale
  congr 1
  funext t i
  rcases t with ⟨b,r⟩|j <;> simp

theorem core_same (D : Data K a q h k) (w : Fin q → Fin a → K) :
    coreMatrix (scale D w) = coreMatrix D := by
  ext i j
  unfold coreMatrix
  rcases ceCode.symm i with ⟨t,i|j|l⟩ <;> rfl

def rscale (w : Fin a → K) (e : Fin k → Fin a) : LE a h k → K
  | .inl (_, .inl i) => w i
  | .inl (_, .inr _) => 1
  | .inr (t, _) => w (e t)

theorem coeff (D : Data K a q h k) (w : Fin q → Fin a → K)
    (e : Fin k → Fin a) (he : LiteralAdaptedEquations.CoordinateMarks D e)
    (b : Fin q) (j : Row a q h) (u : LE a h k) :
    entry D j (localEq b u) * w b j.1 =
      rscale (w b) e u * entry (scale D w) j (localEq b u) := by
  rcases u with ⟨p,i|v|v⟩|⟨t,v|v⟩
  · by_cases hi : i=j.1
    · subst i
      simp only [localEq, entry,if_true,rscale,mul_comm]
      rfl
    · simp [localEq,entry,hi]
  · simp only [localEq,entry,rscale,one_mul,X,scale]
    split <;> simp [Z,mul_assoc,mul_comm]
  · simp only [localEq,entry,rscale,one_mul,X,scale]
    split <;> simp [Y,mul_assoc,mul_comm]
  · simp only [localEq,entry,rscale,X,scale,he t j.1]
    by_cases hi : j.1=e t <;> simp [hi,Z,mul_comm]
  · simp only [localEq,entry,rscale,X,scale,he t j.1]
    by_cases hi : j.1=e t <;> simp [hi,Y,mul_comm]

def coreScale (w : Fin a → K) (v : Fin (nc a h) → K) : Fin (nc a h) → K :=
  fun j => w (crCode.symm j).1 * v j

def borderScale (w : Fin a → K) (z : Fin (nb a h) → K) : Fin (nb a h) → K :=
  fun j => w (localPartition (.inl (brCode.symm j))).1 * z j

theorem move (D : Data K a q h k) (w : Fin q → Fin a → K)
    (e : Fin k → Fin a) (he : LiteralAdaptedEquations.CoordinateMarks D e)
    (b : Fin q) (v : Fin (nc a h) → K) (z : Fin (nb a h) → K)
    (hz : (localMatrix (scale D w) b).mulVec (localVec v z)=0) :
    (localMatrix D b).mulVec (localVec (coreScale (w b) v) (borderScale (w b) z))=0 := by
  have hf (j : Fin (nb a h+nc a h)) :
      localVec (coreScale (w b) v) (borderScale (w b) z) j =
        w b (localAt b j : Row a q h).1 * localVec v z j := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin (nb a h) ⊕ Fin (nc a h) ≃ _).surjective j
    rcases j with j|j
    · rw [localAt_border]
      simp [localVec,borderScale,borderAt]
    · rw [localAt_core]
      simp [localVec,coreScale,coreAt]
  funext i
  have hz' := congrFun hz i
  change _ = (0:K) at hz' ⊢
  rw [← mul_zero (rscale (w b) e (leCode.symm i)),← hz']
  unfold Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hf,← mul_assoc,← mul_assoc]
  exact congrArg (fun x => x * localVec v z j) (coeff D w e he b _ _)

structure Certificate (D : Data K a q h k) (w : Fin q → Fin a → K) where
  coord : Fin k → Fin a
  marks : LiteralAdaptedEquations.CoordinateMarks D coord
  nz : ∀ b i,w b i ≠ 0
  n : ℕ
  d : ℕ
  basis : Matrix (Fin (nc a h)) (Fin n) K
  spans : ∀ v, (coreMatrix D).mulVec v=0 → ∃ x,basis.mulVec x=v
  weights : Fin q → Fin n → K
  compatible : ∀ b x, coreScale (w b) (basis.mulVec x)=
    basis.mulVec (fun i => weights b i*x i)
  border : ∀ b z, (localMatrix D b).mulVec (localVec (0 : Fin (nc a h) → K) z)=0 → z=0
  S : Fin q → Matrix (Fin d) (Fin n) K
  rows : ∀ b x z, (localMatrix D b).mulVec (localVec (basis.mulVec x) z)=0 →
    (S b).mulVec x=0
  full : ∀ x : Fin n → K, (∀ b, (S b).mulVec (fun i => weights b i*x i)=0) → x=0

theorem joint (D : Data K a q h k) (w : Fin q → Fin a → K) (C : Certificate D w) :
    ∀ f, (jointMatrix (scale D w)).mulVec f=0 → f=0 := by
  apply HeadCoreJointLift.kernel
  intro v z hc hz
  rw [core_same] at hc
  obtain ⟨x,rfl⟩ := C.spans _ hc
  have hm (b : Fin q) := move D w C.coord C.marks b _ _ (hz b)
  have hx : x=0 := by
    apply C.full
    intro b
    have hh := hm b
    rw [C.compatible] at hh
    exact C.rows b _ _ hh
  subst x
  refine ⟨Matrix.mulVec_zero _,?_⟩
  intro b
  have hh := hm b
  rw [C.compatible] at hh
  simp only [Pi.zero_apply,mul_zero,← Pi.zero_def,Matrix.mulVec_zero] at hh
  have hzero := C.border b _ hh
  funext j
  exact (mul_eq_zero.mp (congrFun hzero j)).resolve_left (C.nz b _)

local instance primeInstance : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

theorem bounded (ha : 2≤a) (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data ℤ a q h k) (w : Fin q → Fin a → ℤ)
    (C : Certificate (mapData (Int.castRingHom (ZMod 1009)) D)
      (fun b i => (w b i : ZMod 1009))) : SquareWidthAnchors.BoundedSquare a m := by
  apply bounded_of_modular _ _ _ _ _ ha hm hr (scale D w)
  rw [map_scale]
  exact joint _ _ C

end ResearchVerification.Friedland.SquareH2.DiagonalStack
