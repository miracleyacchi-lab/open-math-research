import MixedData
import MixedSlope
import MixedMarkLinear

namespace RectangularH3.OneSided
open scoped Matrix BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]

def pairMY (i₀ : T) (j : MC T) : MC T → ℂ :=
  j.elim (pAxis none + pAxis (some (2,i₀)))
    (fun (k,i) => if k=0 then pAxis (some (0,i)) + pAxis (some (1,i)) else
      if k=1 then pAxis (some (1,i)) + pAxis (some (2,i)) else
        pAxis (some (2,i)) + pAxis (some (0,i)))

def pairMV (j : MJ T) : ℂ :=
  j.elim 0 (fun p => p.elim 1 (fun x => if x.1=2 then 0 else 1))

def mixedU (s : MJ T → ℂ) : T → ℂ := fun i => s (reg 2 i)
def mixedV (s : MJ T → ℂ) (k : Fin 3) : T → ℂ := fun i => s (reg k i)
def mixedD (s : MJ T → ℂ) (k : Fin 3) : T → ℂ := fun i => (s spare - s (reg k i))⁻¹
def mixedM (s : MJ T → ℂ) (k : Fin 3) :=
  doubleCorrected (mixedU s) (mixedV s k) (s spare)

omit [Nonempty T] in
private theorem pair_derivative (s : MJ T → ℂ) (k : Fin 3) (hk : k ≠ 2)
    (i₀ : T) (f : MC T → ℂ) (w : T → ℂ) (μ : ℂ)
    (hS : markFirst (embedPar (pairMY i₀) pairMV) spare f = -(μ+2*(∑ i,w i)))
    (h2 : ∀ i, markFirst (embedPar (pairMY i₀) pairMV) (reg 2 i) f=w i)
    (h : ∀ i, markThird (embedPar (pairMY i₀) pairMV) s (reg k i) f=0) :
    (mixedM s k).mulVec w + μ • (-mixedD s k) = 0 := by
  funext i
  have H := h i
  rw [markThird_from_voices,sum_mj] at H
  have v0 (j : T) : sharedV (embedPar (pairMY i₀) pairMV) (reg 0 j)=1 := by
    simp [sharedV,embedPar,pairMV,reg]
  have v1 (j : T) : sharedV (embedPar (pairMY i₀) pairMV) (reg 1 j)=1 := by
    simp [sharedV,embedPar,pairMV,reg]
  have v2 (j : T) : sharedV (embedPar (pairMY i₀) pairMV) (reg 2 j)=0 := by rfl
  have vk (j : T) : sharedV (embedPar (pairMY i₀) pairMV) (reg k j)=1 := by
    simp [sharedV,embedPar,pairMV,reg,hk]
  have vS : sharedV (embedPar (pairMY i₀) pairMV) (spare : MJ T)=0 := by rfl
  have vE : sharedV (embedPar (pairMY i₀) pairMV) (extra : MJ T)=1 := by rfl
  simp only [v0,v1,v2,vS,vE,vk,hS,h2,sub_self,zero_mul,Finset.sum_const_zero,zero_add,
    zero_sub,neg_mul,mul_neg,neg_neg,one_mul,Finset.sum_neg_distrib] at H
  simp only [mixedM,mixedD,Matrix.mulVec,dotProduct,doubleCorrected,Matrix.of_apply,
    mixedU,mixedV,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul,
    sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  linear_combination -H

set_option maxHeartbeats 600000 in
theorem mixed_pair_local
    (s : MJ T → ℂ) (hs : Function.Injective s)
    (lam : MC T → ℂ) (hlam : Function.Injective lam)
    (hM : IsUnit (mixedM s 0)) (hN : IsUnit (mixedM s 1)) :
    ∃ i₀ : T, ∀ f g : MC T → ℂ,
      (∀ i, markFirst (embedPar (pairMY i₀) pairMV) (reg 0 i) f=0) →
      (∀ i, markSecond (embedPar (pairMY i₀) pairMV) lam (reg 0 i) f=0) →
      (∀ i, markThird (embedPar (pairMY i₀) pairMV) s (reg 0 i) f=0) →
      (∀ i, markFirst (embedPar (pairMY i₀) pairMV) (reg 1 i) g=0) →
      (∀ i, markSecond (embedPar (pairMY i₀) pairMV) lam (reg 1 i) g=0) →
      (∀ i, markThird (embedPar (pairMY i₀) pairMV) s (reg 1 i) g=0) →
      markFirst (embedPar (pairMY i₀) pairMV) extra (f+g)=0 →
      markSecond (embedPar (pairMY i₀) pairMV) lam extra (f+g)=0 →
      f=0 ∧ g=0 := by
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hM (mixedD s 0)
  obtain ⟨i₀,hi₀⟩ : ∃ i, u i≠0 := by
    by_contra! hz
    have hz' : u=0 := funext hz
    rw [hz',Matrix.mulVec_zero] at hu
    let i : T := Classical.choice inferInstance
    have h := (congrFun hu i).symm
    exact (inv_ne_zero (sub_ne_zero.mpr (fun eq => by cases hs eq))) h
  refine ⟨i₀,?_⟩
  intro f g f0 f1 fD g0 g1 gD e0 e1
  have uf (i : T) := ordinary_pair lam f (some (0,i)) (some (1,i))
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst (Option.some.inj (hlam h))))
    (by simpa [markFirst,embed_rel_some,pairMY,reg] using f0 i)
    (by simpa [markSecond,embed_rel_some,pairMY,reg] using f1 i)
  have ug (i : T) := ordinary_pair lam g (some (1,i)) (some (2,i))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst (Option.some.inj (hlam h))))
    (by simpa [markFirst,embed_rel_some,pairMY,reg] using g0 i)
    (by simpa [markSecond,embed_rel_some,pairMY,reg] using g1 i)
  let x (i : T) := f (some (2,i))
  let y (i : T) := g (some (0,i))
  have rows (k : Fin 3) (i : T) (z : MC T → ℂ) :
      markFirst (embedPar (pairMY i₀) pairMV) (reg k i) z =
        if k=0 then z (some (0,i)) + z (some (1,i)) else
        if k=1 then z (some (1,i)) + z (some (2,i)) else
          z (some (2,i)) + z (some (0,i)) := by
    change sharedDot (pairMY i₀ (some (k,i))) z = _
    fin_cases k <;> simp [pairMY,dot_add_l,dot_axis]
  have spare_eq (z : MC T → ℂ) :
      markFirst (embedPar (pairMY i₀) pairMV) spare z =
        -(z none + z (some (2,i₀)) +
          2*((∑ i : T, z (some (0,i))) + (∑ i : T, z (some (1,i))) + ∑ i : T, z (some (2,i)))) := by
    rw [full_spare_row]
    let v := embedPar (pairMY i₀) pairMV
    change -(sharedDot (pAxis none + pAxis (some (2,i₀))) z +
      ∑ k : Fin 3, ∑ i : T, markFirst v (reg k i) z) = _
    dsimp only [v]
    simp [Fin.sum_univ_three,rows,dot_add_l,dot_axis,Finset.sum_add_distrib]
    ring
  have uf0 (i : T) : f (some (0,i))=0 := (uf i).1
  have uf1 (i : T) : f (some (1,i))=0 := (uf i).2
  have ug1 (i : T) : g (some (1,i))=0 := (ug i).1
  have ug2 (i : T) : g (some (2,i))=0 := (ug i).2
  have hx := pair_derivative s 0 (by decide) i₀ f x (f none+x i₀)
    (by simp [spare_eq,x,uf0,uf1]) (fun i => by simp [rows,x,(uf i).1]) fD
  have hy := pair_derivative s 1 (by decide) i₀ g y (g none)
    (by simp [spare_eq,y,ug1,ug2]) (fun i => by simp [rows,y,(ug i).2]) gD
  have he0 : f none + x i₀ + g none=0 := by
    change sharedDot (pAxis none + pAxis (some (2,i₀))) (f+g)=0 at e0
    simpa [dot_add_l,dot_axis,x,(ug i₀).2,add_assoc,add_comm,add_left_comm] using e0
  have he1 : lam none*f none + lam (some (2,i₀))*x i₀ + lam none*g none=0 := by
    change sharedDot (fun p : MC T => lam p * (pAxis none p + pAxis (some (2,i₀)) p)) (f+g)=0 at e1
    have h : (fun p : MC T => lam p * (pAxis none p + pAxis (some (2,i₀)) p)) =
        (fun p => lam p * pAxis none p) + (fun p => lam p * pAxis (some (2,i₀)) p) := by
      funext p
      exact mul_add _ _ _
    rw [h,dot_add_l,dot_axis_weighted,dot_axis_weighted] at e1
    simpa [x,(ug i₀).2,mul_add,add_assoc,add_comm,add_left_comm] using e1
  have hout := mixed_mark_fixed_blocks (mixedM s 0).mulVecLin (mixedM s 1).mulVecLin
    (Matrix.mulVec_injective_iff_isUnit.mpr hM) (Matrix.mulVec_injective_iff_isUnit.mpr hN)
    (-mixedD s 0) (-mixedD s 1) u x y i₀ (by simpa using hu) hi₀
    (f none) (g none) (lam none) (lam (some (2,i₀)))
    (fun h => by cases hlam h) hx hy he0 he1
  refine ⟨?_,?_⟩
  · funext p
    rcases p with _ | ⟨k,i⟩
    · exact hout.2.2.1
    · fin_cases k
      · exact (uf i).1
      · exact (uf i).2
      · exact congrFun hout.1 i
  · funext p
    rcases p with _ | ⟨k,i⟩
    · exact hout.2.2.2
    · fin_cases k
      · exact congrFun hout.2.1 i
      · exact (ug i).1
      · exact (ug i).2

#print axioms mixed_pair_local
end
end RectangularH3.OneSided
