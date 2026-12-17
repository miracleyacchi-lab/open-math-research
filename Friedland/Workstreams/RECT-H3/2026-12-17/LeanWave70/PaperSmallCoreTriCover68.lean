import PaperSmallCoreTriSeed68
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped Matrix
namespace RectangularH3.Paper.SmallSeam
open Module

noncomputable def coreUnit68 {b : ℕ} (j : Fin b) : Fin b → ℂ := Pi.single j 1

def seedHeadSpace68 {b s : ℕ} (hsb : s ≤ b) : Submodule ℂ (Fin b → ℂ) :=
  Submodule.span ℂ (Set.range (fun j : Fin s => coreUnit68 (Fin.castLE hsb j)))

noncomputable def seedCoreMat68 (b s : ℕ) (k : Fin 5) : Matrix (Fin b) (Fin b) ℂ :=
  if k = 0 then 1 else triSeed68 b (k.val*s) 2

noncomputable def seedImage68 {b s : ℕ} (hsb : s ≤ b) (k : Fin 5) : Submodule ℂ (Fin b → ℂ) :=
  (seedHeadSpace68 hsb).map (seedCoreMat68 b s k).mulVecLin

theorem seedImage_cover68 {b s : ℕ} (hs : 0 < s) (hsb : s ≤ b) (hbs : b ≤ 5*s) :
    (⨆ k, seedImage68 hsb k) = ⊤ := by
  classical
  let W := ⨆ k, seedImage68 hsb k
  have head (j : Fin b) (hj : j.val < s) : coreUnit68 j ∈ W := by
    apply (le_iSup (seedImage68 hsb) (0 : Fin 5))
    have h : coreUnit68 j ∈ seedHeadSpace68 hsb :=
      Submodule.subset_span ⟨⟨j.val,hj⟩,rfl⟩
    exact Submodule.mem_map.mpr ⟨coreUnit68 j,h,by simp [seedCoreMat68]⟩
  apply top_unique
  have hb : Submodule.span ℂ (Set.range (coreUnit68 (b:=b))) = ⊤ := by
    have hB : (coreUnit68 (b:=b)) = ⇑(Pi.basisFun ℂ (Fin b)) := by
      funext j
      rw [Pi.basisFun_apply]
      rfl
    rw [hB]
    exact (Pi.basisFun ℂ (Fin b)).span_eq
  rw [← hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let k : Fin 5 := ⟨i.val/s, (Nat.div_lt_iff_lt_mul hs).2 (i.isLt.trans_le hbs)⟩
  let j : Fin b := ⟨i.val%s,(Nat.mod_le _ _).trans_lt i.isLt⟩
  have hj : j.val<s := Nat.mod_lt _ hs
  have hij : i.val=j.val+k.val*s := by
    change i.val=(i.val%s)+(i.val/s)*s
    rw [add_comm,Nat.div_add_mod']
  by_cases hk : k=0
  · have he : i=j := by
      apply Fin.ext
      simpa [hk] using hij
    rw [he]
    exact head j hj
  · have hm : ((j.val:ℂ)+2) • coreUnit68 j + coreUnit68 i ∈ W := by
      apply (le_iSup (seedImage68 hsb) k)
      refine Submodule.mem_map.mpr ⟨coreUnit68 j, Submodule.subset_span ⟨⟨j.val,hj⟩,rfl⟩,?_⟩
      funext r
      change ((seedCoreMat68 b s k) *ᵥ Pi.single j (1:ℂ)) r = _
      rw [Matrix.mulVec_single_one,seedCoreMat68,if_neg hk]
      have he : (r.val=j.val+k.val*s) ↔ r=i :=
        ⟨fun h => Fin.ext (h.trans hij.symm),fun h => by rw [h,hij]⟩
      change (if r=j then (j.val:ℂ)+2 else 0) + (if r.val=j.val+k.val*s then 1 else 0) =
        ((j.val:ℂ)+2)*((Pi.single j (1:ℂ) : Fin b → ℂ) r) + ((Pi.single i (1:ℂ) : Fin b → ℂ) r)
      simp only [he]
      by_cases hjr : r=j <;> by_cases hir : r=i <;> simp [Pi.single_apply,hjr,hir]
    have hx := W.sub_mem hm (W.smul_mem ((j.val:ℂ)+2) (head j hj))
    rwa [add_sub_cancel_left] at hx

#print axioms seedImage_cover68
end RectangularH3.Paper.SmallSeam
