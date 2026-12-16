import AugmentedWord36

/-! The derivative of a joint-maximal pencil respects *every* tangent
    intersection. The word need not have been chosen independently of
    the marks. The unmarked global pencil and one marked pencil per
    label are used at the very same word, not combined across witnesses. -/
namespace RectangularH3.FortyEight
open Matrix Module MvPolynomial
noncomputable section
variable {r a b c H J₀ : ℕ}

theorem arm_pencil36 (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (hj : JointMax36 r a b c J₀) (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z)))
    (i : Fin r) (he : Gale.rankC ((joint36 u i).map (eval z)) = J₀)
    (v : Vel28 r a b c → ℂ) (hv : v ∈ jacKernel28 z) (t : ℂ) :
    let A := (wordMatrix31 u).map (eval z)
    let C₀ := (arm36 a b c i).map (eval z)
    Gale.rankC (joinCols36 A C₀ + t • joinCols36 (wordSlope32 z v) (0 : Matrix _ (Fin a ⊕ Fin b) ℂ))
      ≤ Gale.rankC (joinCols36 A C₀) := by
  intro A C₀
  obtain ⟨w,hwe,hws,hwk⟩ := orbit_kernel31 z hr hm _ ((jacKernel28 z).add_mem (hu z)
    ((jacKernel28 z).smul_mem t hv))
  have h := (hj w z i hws hwk).trans_eq he.symm
  rw [joint_eval36,joint_eval36,direction36 u z v t w hwe] at h
  have h' : joinCols36 A C₀ + t • joinCols36 (wordSlope32 z v) (0 : Matrix _ (Fin a ⊕ Fin b) ℂ)
      = joinCols36 (A+t • wordSlope32 z v) C₀ := by
    apply Matrix.ext
    rintro p (j|j)
    · rfl
    · simp [joinCols36]
  rw [h']
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem respects_pencil36 (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (hj : JointMax36 r a b c J₀) (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z)))
    (he : ∀ i, Gale.rankC ((joint36 u i).map (eval z)) = J₀)
    (v : Vel28 r a b c → ℂ) (hv : v ∈ jacKernel28 z)
    (D : PairQ31 z →ₗ[ℂ] (PairQ31 z ⧸ wordSpanQ31 u z))
    (hD : ∀ j, D (wordY31 u z j) = (wordSpanQ31 u z).mkQ (projected32 z v j)) :
    respects34 (wordSpanQ31 u z) (tangentQ31 z) D := by
  let Q := radialSpan28 z
  let S := wordSpanQ31 u z
  let A := (wordMatrix31 u).map (eval z)
  let B := wordSlope32 z v
  let q := Q.mkQ.comp (unflat32 a b)
  intro i x hx
  let C₀ := (arm36 a b c i).map (eval z)
  let T := (tangentQ31 z i).map S.mkQ
  let f := T.mkQ.comp (S.mkQ.comp q)
  let g := T.mkQ.comp (D.comp q)
  have hf : LinearMap.range (joinCols36 A C₀).mulVecLin ≤ LinearMap.ker f := by
    rw [join_range36]
    apply sup_le
    · unfold A
      rw [word_range31]
      rintro _ ⟨X,hX,rfl⟩
      apply LinearMap.mem_ker.mpr
      change T.mkQ (S.mkQ (Q.mkQ X)) = 0
      have h : S.mkQ (Q.mkQ X)=0 := (Submodule.Quotient.mk_eq_zero S).mpr ⟨X,hX,rfl⟩
      rw [h,map_zero]
    · unfold C₀
      rw [arm_range36]
      rintro _ ⟨X,hX,rfl⟩
      apply LinearMap.mem_ker.mpr
      exact (Submodule.Quotient.mk_eq_zero T).mpr ⟨Q.mkQ X,⟨X,hX,rfl⟩,rfl⟩
  obtain ⟨F,hF⟩ := pencil_descent32 _ _ (arm_pencil36 u hu hj z hr hm i (he i) v hv) f hf
  have hA : LinearMap.range A.mulVecLin ≤ LinearMap.ker (F-g) := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    have h : F (A.col j) = f (B.col j) := hF (.inl j)
    rw [LinearMap.sub_apply,h,sub_eq_zero]
    cases j with
    | inl j =>
      have e : A.col (.inl j) = flat28 a b (Radial25 (z ∘ Sum.inl) j) := by
        funext ⟨k,l⟩
        exact congrFun (congrFun (rad_value31 z j) k) l
      have e' : B.col (.inl j) = 0 := rfl
      rw [e,e',map_zero]
      change 0 = T.mkQ (D (Q.mkQ (Radial25 (z ∘ Sum.inl) j)))
      have hz : Q.mkQ (Radial25 (z ∘ Sum.inl) j)=0 :=
        (Submodule.Quotient.mk_eq_zero Q).mpr (Submodule.subset_span (Set.mem_range_self j))
      rw [hz,map_zero,map_zero]
    | inr j =>
      have e : A.col (.inr j) = flat28 a b (component28 z j (eval z ∘ u)) := by
        funext ⟨k,l⟩
        exact congrFun (congrFun (word_value31 u z j) k) l
      rw [e]
      exact congrArg T.mkQ (hD j).symm
  have hC : LinearMap.range C₀.mulVecLin ≤ LinearMap.ker F := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    have h : F (C₀.col j) = f 0 := hF (.inr j)
    exact h.trans (map_zero _)
  have hxT := hx.1
  have hxS := hx.2
  obtain ⟨X,hX,hx'⟩ := hxT
  obtain ⟨Y,hY,hy'⟩ := hxS
  have hxy : X-Y ∈ Q := by
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    change Q.mkQ (X-Y)=0
    rw [map_sub,hx',hy',sub_self]
  have hX' : X ∈ wordSpace31 u z := by
    have h : X-Y ∈ wordSpace31 u z := Submodule.mem_sup_left hxy
    simpa only [sub_add_cancel] using (wordSpace31 u z).add_mem h hY
  unfold A at hA
  unfold C₀ at hC
  rw [word_range31] at hA
  rw [arm_range36] at hC
  have h₀ := LinearMap.mem_ker.mp (hA ⟨X,hX',rfl⟩)
  have h₁ := LinearMap.mem_ker.mp (hC ⟨X,hX,rfl⟩)
  rw [LinearMap.sub_apply,sub_eq_zero,h₁] at h₀
  apply (Submodule.Quotient.mk_eq_zero T).mp
  rw [← hx']
  exact h₀.symm

set_option backward.isDefEq.respectTransparency false in
theorem layer_charge36 (u : KernelWord31 r a b c) (hu : WordKer31 u)
    (hmax : WordMax32 r a b c H) (hj : JointMax36 r a b c J₀)
    (z : TripleMarks28 r a b c → ℂ)
    (hr : LinearIndependent ℂ (Radial25 (z ∘ Sum.inl)))
    (hm : ∀ x, Gale.rankC ((jac28 r a b c).map (eval x)) ≤
      Gale.rankC ((jac28 r a b c).map (eval z)))
    (he : ∀ i, Gale.rankC ((joint36 u i).map (eval z)) = J₀)
    (hd : finrank ℂ (wordSpace31 u z) = r+H)
    (hT : ∀ i, LinearMap.range (pairMap28 (z ∘ Sum.inl) i) ⊓ radialSpan28 z =
      ownLine28 z i)
    (ha : 2 ≤ a+b+c)
    (F : Eqns30 r a b c)
    (hF : Contact.Generic (fun x => LinearMap.ker (sectionMap28 x F) = wordSpace31 u x))
    (hz : LinearMap.ker (sectionMap28 z F) = wordSpace31 u z)
    (hS : finrank ℂ (wordSpanQ31 u z) = H)
    (hl : LocalMax34 F z) :
    r*(a+b+c-2) + c*H ≤ finrank ℂ (jacImage28 z) +
      finrank ℂ (layer34 (wordSpanQ31 u z) (tangentQ31 z) (wordY31 u z) ⊤) := by
  let S := wordSpanQ31 u z
  let Y := wordY31 u z
  let W := layer34 S (tangentQ31 z) Y ⊤
  let A := (combine31 z).domRestrict W
  have hW (v) (hv : v ∈ jacKernel28 z) : projected32 z v ∈ W := by
    obtain ⟨hT',D,hD⟩ := all_compatible32 u hu hmax z hr hm hd v hv
    exact ⟨hT',fun _ => Submodule.mem_top,D,respects_pencil36 u hu hj z hr hm he v hv D hD,hD⟩
  have h₁ : r*(a+b+c-2) ≤ finrank ℂ (jacImage28 z) + finrank ℂ (LinearMap.ker A) :=
    kernel_charge32 ha z hr hT W hW
  have h₂ : c*H ≤ finrank ℂ (LinearMap.range A) := by
    apply word_targets31 S Y (word_span31 u z) hS
    intro i k
    exact ⟨⟨_,layer_word34 u F hF z hz hl i k⟩,
      combine_slice31 z _ k _ (derived_jac31 u hu z i k)⟩
  have h := A.finrank_range_add_finrank_ker
  change _ ≤ _ + finrank ℂ W
  exact (Nat.add_le_add h₁ h₂).trans_eq (by rw [Nat.add_assoc,Nat.add_comm _ (finrank ℂ (LinearMap.range A)),h])

#print axioms arm_pencil36
#print axioms respects_pencil36
#print axioms layer_charge36
end
end RectangularH3.FortyEight
