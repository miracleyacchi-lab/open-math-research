import MixedData
import PencilCauchy

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def thirdMY (j : MC T) : MC T → ℂ :=
  j.elim (pAxis none - ∑ i : T, pAxis (some (1,i)))
    (fun (k,i) => if k=0 then pAxis (some (1,i)) else
      if k=1 then pAxis (some (0,i)) else pAxis (some (2,i)) + pAxis (some (0,i)))

def thirdMV (j : MJ T) : ℂ :=
  j.elim 0 (fun p => p.elim 1 (fun x => if x.1=2 then 1 else 0))

def thirdMarkSelector (j : MJ T) : Prop :=
  j = spare ∨ ∃ i : T, j = reg 2 i

theorem mixed_third_local (s : MJ T → ℂ) (hs : Function.Injective s)
    (lam f : MC T → ℂ) (hlam : Function.Injective lam)
    (h0 : ∀ i, markFirst (embedPar thirdMY thirdMV) (reg 2 i) f=0)
    (h1 : ∀ i, markSecond (embedPar thirdMY thirdMV) lam (reg 2 i) f=0)
    (hS : markFirst (embedPar thirdMY thirdMV) spare f=0)
    (hD : ∀ i, markThird (embedPar thirdMY thirdMV) s (reg 2 i) f=0) : f=0 := by
  classical
  have pair (i : T) := ordinary_pair lam f (some (2,i)) (some (0,i))
    (fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst (Option.some.inj (hlam h))))
    (by simpa [markFirst,embed_rel_some,thirdMY,reg] using h0 i)
    (by simpa [markSecond,embed_rel_some,thirdMY,reg] using h1 i)
  have r0 (i : T) : markFirst (embedPar thirdMY thirdMV) (reg 0 i) f = f (some (1,i)) := by
    change sharedDot (thirdMY (some (0,i))) f = _
    simp [thirdMY,dot_axis]
  have r1 (i : T) : markFirst (embedPar thirdMY thirdMV) (reg 1 i) f = 0 := by
    change sharedDot (thirdMY (some (1,i))) f = _
    simp [thirdMY,dot_axis,(pair i).2]
  have re : markFirst (embedPar thirdMY thirdMV) extra f =
      f none - ∑ i : T, f (some (1,i)) := by
    change sharedDot (thirdMY none) f = _
    simp [thirdMY,sub_eq_add_neg,dot_neg_l,dot_add_l,dot_sum_l,dot_axis]
  have hs' : markFirst (embedPar thirdMY thirdMV) spare f = -(f none) := by
    rw [full_spare_row]
    let v := embedPar (thirdMY (T:=T)) thirdMV
    change -(markFirst v extra f + ∑ k : Fin 3, ∑ i : T, markFirst v (reg k i) f) = _
    simp [v,Fin.sum_univ_three,r0,r1,h0,re]
  have fD : f none=0 := by rwa [hs',neg_eq_zero] at hS
  have hc (i : T) : ∑ j : T, (f (some (1,j))) / (s (reg 0 j)-s (reg 2 i))=0 := by
    have h := hD i
    rw [markThird_from_voices,sum_mj] at h
    have v0 (j : T) : sharedV (embedPar thirdMY thirdMV) (reg 0 j)=0 := by rfl
    have v1 (j : T) : sharedV (embedPar thirdMY thirdMV) (reg 1 j)=0 := by rfl
    have v2 (j : T) : sharedV (embedPar thirdMY thirdMV) (reg 2 j)=1 := by rfl
    have ve : sharedV (embedPar thirdMY thirdMV) (extra : MJ T)=1 := by rfl
    have vs : sharedV (embedPar thirdMY thirdMV) (spare : MJ T)=0 := by rfl
    simp only [hS,r0,r1,h0,v0,v1,v2,ve,vs,mul_zero,sub_self,zero_mul,zero_sub,
      Finset.sum_const_zero,zero_add,add_zero,neg_mul,one_mul,Finset.sum_neg_distrib,neg_eq_zero] at h
    simpa only [div_eq_mul_inv,mul_comm] using h
  have hB := Packing.cauchy_kernel (fun j => s (reg 0 j)) (fun i => -s (reg 2 i))
    (fun i j h => congrArg Prod.snd (Option.some.inj (Option.some.inj (hs h))))
    (fun i j h => congrArg Prod.snd (Option.some.inj (Option.some.inj (hs (neg_injective h)))))
    (fun j i => by
      rw [add_comm,← sub_eq_add_neg]
      exact sub_ne_zero.mpr fun h =>
        (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst (Option.some.inj (Option.some.inj (hs h)))))
    (by rfl) (fun j => f (some (1,j))) (fun i => by simpa [add_comm,← sub_eq_add_neg] using hc i)
  funext p
  rcases p with _ | ⟨k,i⟩
  · exact fD
  · fin_cases k
    · exact (pair i).2
    · exact hB i
    · exact (pair i).1

#print axioms mixed_third_local
end
end RectangularH3.OneSided
