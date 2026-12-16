import GConormal

/-! A third frame for m+2 receiver slots, with a two-dimensional
quotient on the second planar block. Based on the three-mark frame. -/

namespace RectangularH3.OneSided.Many
open scoped BigOperators
noncomputable section
variable {m : ℕ} {P U J : Type*} [Fintype U] [DecidableEq U]

abbrev Bucket (m : ℕ) := Fin 2 ⊕ Fin m

abbrev ThirdIndex (U : Type*) (m : ℕ) := Fin 2 ⊕ (U ⊕ Bucket m)
abbrev Third (U : Type*) (m : ℕ) := ThirdIndex U m → ℂ

def thirdPi : Third U m →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun f d := f (.inl d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def thirdS : (Fin 2 → ℂ) →ₗ[ℂ] Third U m where
  toFun f := Sum.elim f (fun _ => 0)
  map_add' _ _ := by funext d; cases d <;> simp
  map_smul' _ _ := by funext d; cases d <;> simp

omit [Fintype U] [DecidableEq U] in
theorem third_section : Function.RightInverse (thirdS (U:=U) (m:=m)) thirdPi := fun _ => rfl

def thirdI (pindex : P ≃ Fin 2 ⊕ U) (color : P → Fin 2) (p : P) : Third U m :=
  pAxis (.inl (color p)) + (pindex p).elim (fun _ => 0) (fun u => pAxis (.inr (.inl u)))

def thirdW (k : Bucket m) : Third U m := pAxis (.inr (.inr k))

def thirdZ (jindex : J ≃ U ⊕ Bucket m) (mark : J → Bucket m) (j : J) : Third U m :=
  (jindex j).elim (fun u => pAxis (.inr (.inl u))) (fun _ => 0) + thirdW (mark j)

omit [Fintype U] in
theorem third_i_pi (pindex : P ≃ Fin 2 ⊕ U) (color : P → Fin 2) (p : P) :
    thirdPi (thirdI (m:=m) pindex color p) = pAxis (color p) := by
  funext d
  simp only [thirdPi,LinearMap.coe_mk,AddHom.coe_mk,thirdI,Pi.add_apply]
  cases h : pindex p <;> simp [pAxis]

omit [Fintype U] in
private theorem i_rep (pindex : P ≃ Fin 2 ⊕ U) (color : P → Fin 2)
    (hc : ∀ d, color (pindex.symm (.inl d)) = d) (d : Fin 2) :
    thirdI (m:=m) pindex color (pindex.symm (.inl d)) = pAxis (.inl d) := by
  simp [thirdI,hc]

omit [Fintype U] in
private theorem i_tail (pindex : P ≃ Fin 2 ⊕ U) (color : P → Fin 2) (u : U) :
    thirdI (m:=m) pindex color (pindex.symm (.inr u)) =
      pAxis (.inl (color (pindex.symm (.inr u)))) + pAxis (.inr (.inl u)) := by
  simp [thirdI]

theorem third_span_iw (pindex : P ≃ Fin 2 ⊕ U) (color : P → Fin 2)
    (hc : ∀ d, color (pindex.symm (.inl d)) = d) :
    Submodule.span ℂ (Set.range (thirdI (m:=m) pindex color) ∪ Set.range thirdW) = ⊤ := by
  let L := Submodule.span ℂ (Set.range (thirdI (m:=m) pindex color) ∪ Set.range thirdW)
  have hI (p : P) : thirdI (m:=m) pindex color p ∈ L := Submodule.subset_span (Or.inl ⟨p,rfl⟩)
  have hW (k : Bucket m) : thirdW k ∈ L := Submodule.subset_span (Or.inr ⟨k,rfl⟩)
  have hL (d : Fin 2) : pAxis (.inl d) ∈ L := i_rep (m:=m) pindex color hc d ▸ hI _
  have hU (u : U) : pAxis (.inr (.inl u)) ∈ L := by
    have t := L.sub_mem (hI (pindex.symm (.inr u))) (hL (color (pindex.symm (.inr u))))
    simpa [i_tail] using t
  have all (d : ThirdIndex U m) : pAxis d ∈ L := by
    rcases d with d | u | k
    · exact hL d
    · exact hU u
    · exact hW k
  apply top_unique
  intro f _
  rw [p_expand f]
  exact L.sum_mem (fun d _ => L.smul_mem _ (all d))

omit [Fintype U] in
theorem third_mark (pindex : P ≃ Fin 2 ⊕ U) (color : P → Fin 2)
    (hc : ∀ d, color (pindex.symm (.inl d)) = d)
    (jindex : J ≃ U ⊕ Bucket m) (mark : J → Bucket m) (j : J) :
    thirdZ jindex mark j - thirdW (mark j) ∈
      Submodule.span ℂ (Set.range (thirdI (m:=m) pindex color)) := by
  let L := Submodule.span ℂ (Set.range (thirdI (m:=m) pindex color))
  have hI (p : P) : thirdI (m:=m) pindex color p ∈ L := Submodule.subset_span ⟨p,rfl⟩
  have hL (d : Fin 2) : pAxis (.inl d) ∈ L := i_rep (m:=m) pindex color hc d ▸ hI _
  have hU (u : U) : pAxis (.inr (.inl u)) ∈ L := by
    have t := L.sub_mem (hI (pindex.symm (.inr u))) (hL (color (pindex.symm (.inr u))))
    simpa [i_tail] using t
  simp only [thirdZ,add_sub_cancel_right]
  cases h : jindex j with
  | inl u => exact hU u
  | inr k => exact L.zero_mem

theorem third_ker (jindex : J ≃ U ⊕ Bucket m) (mark : J → Bucket m)
    (hm : ∀ k, mark (jindex.symm (.inr k)) = k) :
    (thirdPi (U:=U) (m:=m)).ker ≤ Submodule.span ℂ (Set.range (thirdZ jindex mark)) := by
  let L := Submodule.span ℂ (Set.range (thirdZ jindex mark))
  have hZ (j : J) : thirdZ jindex mark j ∈ L := Submodule.subset_span ⟨j,rfl⟩
  have hW (k : Bucket m) : thirdW k ∈ L := by
    simpa [thirdZ,hm] using hZ (jindex.symm (.inr k))
  have hU (u : U) : pAxis (.inr (.inl u)) ∈ L := by
    have t := L.sub_mem (hZ (jindex.symm (.inl u))) (hW (mark (jindex.symm (.inl u))))
    simpa [thirdZ] using t
  intro f hf
  have h0 (d : Fin 2) : f (.inl d)=0 := congrFun hf d
  rw [p_expand f]
  refine L.sum_mem (fun j _ => ?_)
  rcases j with d | u | k
  · rw [h0,zero_smul]; exact L.zero_mem
  · exact L.smul_mem _ (hU u)
  · exact L.smul_mem _ (hW k)

#print axioms third_span_iw
#print axioms third_mark
#print axioms third_ker
end
end RectangularH3.OneSided.Many
