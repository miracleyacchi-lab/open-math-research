import ModularLift
import Mathlib.Analysis.Complex.Basic

namespace RectangularH3.Paper.SmallSeam
abbrev JS := Fin 26 ⊕ Fin 10
abbrev P := ZMod 1009
local instance : Fact ((1:ℕ)<1009) := ⟨by decide⟩
def modm (A : Matrix JS JS ℤ) : Matrix JS JS P := A.map (Int.castRingHom P)

theorem base_nonzero (B : Matrix JS JS ℤ) (T : Matrix JS JS P)
    (hBT : modm B*T=1) : (B.map (Int.castRingHom ℂ)).det≠0 := by
  refine int_det_nonzero_of_mod (p:=1009) B (fun h => ?_)
  have hd := congrArg Matrix.det hBT
  change (modm B).det=0 at h
  rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at hd
  exact zero_ne_one hd

theorem project_nonzero (A B : Matrix JS JS ℤ) (T : Matrix JS JS P)
    (D V : Matrix (Fin 10) (Fin 10) P)
    (hBT : modm B*T=1)
    (htop : ∀ i k, A (Sum.inl i) k=B (Sum.inl i) k)
    (hproj : ∀ i j, (modm A*T) (Sum.inr i) (Sum.inr j)=D i j)
    (hDV : D*V=1) : (A.map (Int.castRingHom ℂ)).det≠0 := by
  have ht (i : Fin 26) (k : JS) :
      (modm A*T) (Sum.inl i) k=(1 : Matrix JS JS P) (Sum.inl i) k := by
    rw [←hBT]
    simp only [modm,Matrix.mul_apply,Matrix.map_apply,htop]
  let C : Matrix (Fin 10) (Fin 26) P :=
    fun i j => (modm A*T) (Sum.inr i) (Sum.inl j)
  have hblock : modm A*T=Matrix.fromBlocks 1 0 C D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simpa [Matrix.fromBlocks,Matrix.one_apply] using ht i (Sum.inl j)
    · simpa [Matrix.fromBlocks,Matrix.one_apply] using ht i (Sum.inr j)
    · rfl
    · exact hproj i j
  have hd : D.det≠0 := by
    intro hv
    have he := congrArg Matrix.det hDV
    rw [Matrix.det_mul,hv,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  have hdet : (modm A*T).det≠0 := by
    rw [hblock,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
    exact hd
  refine int_det_nonzero_of_mod (p:=1009) A (fun h => hdet ?_)
  change (modm A).det=0 at h
  rw [Matrix.det_mul,h,zero_mul]
#print axioms base_nonzero
#print axioms project_nonzero
end RectangularH3.Paper.SmallSeam
