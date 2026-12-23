import EvenDivisorPrefixKernel1442
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix
noncomputable section

def normalRawReplace1442 {N l B:ℕ} (p:NormalRaw1442 N l B→ℂ)
    (s:Fin N) (x:Fin l→ℂ) (y:Fin B→ℂ) : NormalRaw1442 N l B→ℂ
  | .inl (i,j)=>if i=s then x j else p (.inl (i,j))
  | .inr (i,j)=>if i=s then y j else p (.inr (i,j))

theorem normalRawReplaceZ1442 {N l B:ℕ} (p:NormalRaw1442 N l B→ℂ)
    (s:Fin N) (x:Fin l→ℂ) (y:Fin B→ℂ) (i:Fin N) :
    normalRawZ1442 (normalRawReplace1442 p s x y) i=if i=s then x else normalRawZ1442 p i := by
  funext j
  by_cases h:i=s <;> simp [normalRawZ1442,normalRawReplace1442,h]
theorem normalRawReplaceY1442 {N l B:ℕ} (p:NormalRaw1442 N l B→ℂ)
    (s:Fin N) (x:Fin l→ℂ) (y:Fin B→ℂ) (i:Fin N) :
    normalRawY1442 (normalRawReplace1442 p s x y) i=if i=s then y else normalRawY1442 p i := by
  funext j
  by_cases h:i=s <;> simp [normalRawY1442,normalRawReplace1442,h]

/-- Replacing just the next original extra point gives the actual
kernel of its two usual rows on the previously retained solution
space. This relates global prefix-maximality to the local choice in
§6.160 without any independent re-selection of preceding coordinates. -/
theorem prefix_replace_kernel1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k)) (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (p:NormalRaw1442 N l B→ℂ) (s:Fin N) (x:Fin l→ℂ) (y:Fin B→ℂ) :
    let A:=prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) s.val
    let p':=normalRawReplace1442 p s x y
    prefixSolution1442 D P Q (normalRawZ1442 p') (normalRawY1442 p') (s.val+1)=
      (LinearMap.ker (usualTwoConditions1405 A P Q x y)).map A.subtype := by
  dsimp only
  let A:=prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) s.val
  let p':=normalRawReplace1442 p s x y
  change prefixSolution1442 D P Q (normalRawZ1442 p') (normalRawY1442 p') (s.val+1)=_
  ext F
  rw [prefixSolution_mem1442]
  constructor
  · rintro ⟨hD,hTests⟩
    have hA : F∈A := by
      rw [prefixSolution_mem1442]
      refine ⟨hD,?_⟩
      intro i hi
      have hn:i≠s:=fun h=>by rw [h] at hi;exact Nat.lt_irrefl _ hi
      have ht:=hTests i (by omega)
      dsimp [p'] at ht
      simpa only [normalRawReplaceZ1442,normalRawReplaceY1442,if_neg hn] using ht
    refine ⟨⟨F,hA⟩,?_ ,rfl⟩
    change (usualTwoConditions1405 A P Q x y) ⟨F,hA⟩=0
    have ht:=hTests s (by omega)
    dsimp [p'] at ht
    simp only [normalRawReplaceZ1442,normalRawReplaceY1442] at ht
    funext i
    fin_cases i
    · exact ht.1
    · exact ht.2
  · rintro ⟨G,hG,rfl⟩
    have hA:=G.property
    rw [prefixSolution_mem1442] at hA
    refine ⟨hA.1,?_⟩
    intro i hi
    by_cases he:i=s
    · subst i
      dsimp [p']
      simp only [normalRawReplaceZ1442,normalRawReplaceY1442]
      have hh:=LinearMap.mem_ker.mp hG
      exact ⟨congrFun hh 0,congrFun hh 1⟩
    · have hlt:i.val<s.val := by
        have hne:i.val≠s.val:=fun h=>he (Fin.ext h)
        omega
      have ht:=hA.2 i hlt
      dsimp [p']
      simpa only [normalRawReplaceZ1442,normalRawReplaceY1442,if_neg he] using ht

/-- Simultaneous prefix-maximality supplies the actual advance
dimension condition of ordinary_tail_elimination1442. -/
theorem prefix_max_advance1442 {N l B k:ℕ}
    (D:Submodule ℂ (Form1442 l k)) (P Q:(Fin B→ℂ)→ₗ[ℂ](Fin k→ℂ))
    (p:NormalRaw1442 N l B→ℂ)
    (hMax:∀ j≤N,∀ p':NormalRaw1442 N l B→ℂ,Module.finrank ℂ (prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j)≤
      Module.finrank ℂ (prefixSolution1442 D P Q (normalRawZ1442 p') (normalRawY1442 p') j)) :
    ∀ j<N,∀ x y,
      Module.finrank ℂ (prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) (j+1))≤
      Module.finrank ℂ (LinearMap.ker (usualTwoConditions1405
        (prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j) P Q x y)) := by
  intro j hj x y
  let s:Fin N:=⟨j,hj⟩
  let A:=prefixSolution1442 D P Q (normalRawZ1442 p) (normalRawY1442 p) j
  let p':=normalRawReplace1442 p s x y
  have h:=hMax (j+1) (by omega) p'
  have hEq:=prefix_replace_kernel1442 D P Q p s x y
  dsimp only at hEq
  change prefixSolution1442 D P Q (normalRawZ1442 p') (normalRawY1442 p') (j+1)=
    (LinearMap.ker (usualTwoConditions1405 A P Q x y)).map A.subtype at hEq
  rw [hEq] at h
  have he:= (Submodule.equivMapOfInjective A.subtype A.injective_subtype
      (LinearMap.ker (usualTwoConditions1405 A P Q x y))).finrank_eq
  rw [←he] at h
  exact h

#print axioms prefix_replace_kernel1442
#print axioms prefix_max_advance1442
end
end RectangularH3.EvenDivisor
