import Compress
import FAR5ArmChartsSharedCoverMin2039
import FAR5BandedEliminationCertificateV32039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {a b r q k p n0 W0 out E d L : ℕ} [Fact (Nat.Prime p)]

def castX (x:FACombo.ZRows r a) : Fin r→Fin a→ZMod p := fun t i=>x t i
def castY (y:FACombo.ZRows r b) : Fin r→Fin b→ZMod p := fun t j=>y t j
def flat (f:FACombo.Mat a b p) : Cell a b→ZMod p := fun ij=>f ij.1 ij.2

def sharedMarks (marks:(Fin q⊕Fin k)↪Fin r) : Fin q↪Fin r :=
  ⟨fun j=>marks (.inl j),fun _ _ eq=>Sum.inl_injective (marks.injective eq)⟩
def dedicatedMarks (marks:(Fin q⊕Fin k)↪Fin r) : Fin k↪Fin r :=
  ⟨fun j=>marks (.inr j),fun _ _ eq=>Sum.inr_injective (marks.injective eq)⟩

def gamma (W:FACombo.ZRows k q) : Matrix (Fin k) (Fin q) (ZMod p) := fun i j=>W i j

/-- Exact read of the ORIGINAL Compress.rad condition, not a substituted
radial matrix. The original row is y-weighted sum over x-weighted
entries; flattening into true cells gives precisely the product row. -/
theorem radRead (x:FACombo.ZRows r a) (y:FACombo.ZRows r b) (f:FACombo.Mat a b p)
    (h:FACombo.rad x y f) : (radialRows (castX (p:=p) x) (castY (p:=p) y)).mulVec (flat f)=0 := by
  classical
  funext t
  change (∑uv:Fin b×Fin a,(x t uv.2:ZMod p)*(y t uv.1:ZMod p)*f uv.1 uv.2)=0
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑j:Fin b,(y t j:ZMod p)*(∑i:Fin a,(x t i:ZMod p)*f j i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := h t

/-- Read the two original physical owner-arm conditions as literal
matrix rows on the same original cells. The orientation agrees with
Compress.systematic and the original Equations.lean arm proofs. -/
theorem armRead (x:FACombo.ZRows r a) (y:FACombo.ZRows r b) (t:Fin r) (f:FACombo.Mat a b p)
    (h:FACombo.arm x y t f) : (armRows (castX (p:=p) x) (castY (p:=p) y) t).mulVec (flat f)=0 := by
  classical
  funext z
  rcases z with i|j
  · change (∑uv:Fin b×Fin a,(if uv.2=i then (y t uv.1:ZMod p) else 0)*f uv.1 uv.2)=0
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑k:Fin b,(y t k:ZMod p)*f k i := by
        apply Finset.sum_congr rfl
        intro k _
        simp [ite_mul]
      _ = _ := h.1 i
  · change (∑uv:Fin b×Fin a,(if uv.1=j then (x t uv.2:ZMod p) else 0)*f uv.1 uv.2)=0
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simpa using h.2 j
    · intro k _ ne
      simp [ne]
    · simp

theorem blendRead (W:FACombo.ZRows k q) (f:Fin q→FACombo.Mat a b p) (i:Fin k) :
    ∑j:Fin q,gamma (p:=p) W i j • flat (f j)=flat (FACombo.blend W f i) := by
  funext uv
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

#print axioms radRead
#print axioms armRead
#print axioms blendRead
end
end FACombo.R5
