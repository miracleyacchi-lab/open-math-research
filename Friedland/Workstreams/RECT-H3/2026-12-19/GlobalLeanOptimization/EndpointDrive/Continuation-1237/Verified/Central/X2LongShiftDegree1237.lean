import X2LongDegreeCut1237

namespace RectangularH3.X2
open Polynomial Matrix

/-- §6.12/§8.27: for both widths q+1 and q+2, bound each component
of G by its own specified diagonal exponent, not the smaller exponent q
uniformly. -/
theorem long_shift_degree1237 {k I : Type*} [Field k]
    [Fintype I] [DecidableEq I] (S : Matrix I I k) (d : I → ℕ)
    (hS : Function.Injective S.mulVec) (hd : ∀ j, 0 < d j)
    (F G : I → k[X]) (he : (longIdealMatrix1237 S d).mulVec G = F)
    (N : ℕ) (hF : ∀ i r, N ≤ r → (F i).coeff r = 0) :
    ∀ j n, N ≤ n + d j → (G j).coeff n = 0 := by
  classical
  have shiftZero (r : ℕ) (hNr : N ≤ r) (hz : ∀ i, (G i).coeff r = 0) :
      ∀ j, (if d j ≤ r then (G j).coeff (r-d j) else 0) = 0 := by
    let W : I → k := fun j => if d j ≤ r then (G j).coeff (r-d j) else 0
    have hW : S.mulVec W = 0 := by
      funext i
      have h := long_ideal_coeff1237 S d G r i
      have hf := congrArg (fun f : I → k[X] => (f i).coeff r) he
      rw [hf, hF i r hNr, hz i, zero_add] at h
      exact h.symm
    have := hS (by rw [hW, Matrix.mulVec_zero] : S.mulVec W = S.mulVec 0)
    intro j
    exact congrFun this j
  have hG : ∀ i n, N ≤ n → (G i).coeff n = 0 := by
    intro i n hn
    by_contra hni
    let U := Finset.univ.biUnion (fun j : I => (G j).support)
    have hnU : n ∈ U := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, mem_support_iff.mpr hni⟩
    have hne : U.Nonempty := ⟨n,hnU⟩
    let m := U.max' hne
    have hm : m ∈ U := Finset.max'_mem U hne
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
    let r := m+d j
    have hr : m<r := by have := hd j; omega
    have hNr : N ≤ r := hn.trans ((Finset.le_max' U n hnU).trans hr.le)
    have hz (i : I) : (G i).coeff r = 0 := by
      by_contra hi
      have hrU : r ∈ U := Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,mem_support_iff.mpr hi⟩
      exact (not_le_of_gt hr) (Finset.le_max' U r hrU)
    have hj0 := shiftZero r hNr hz j
    have hdj : d j ≤ r := Nat.le_add_left _ _
    have hsub : r - d j = m := by dsimp [r]; omega
    rw [if_pos hdj, hsub] at hj0
    exact (mem_support_iff.mp hj) hj0
  intro j n hn
  have h := shiftZero (n+d j) hn (fun i => hG i _ hn) j
  have hle : d j ≤ n + d j := Nat.le_add_left _ _
  rw [if_pos hle, Nat.add_sub_cancel] at h
  exact h

#print axioms long_shift_degree1237
end RectangularH3.X2
