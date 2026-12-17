import MixedContactScales

/-! The exact local kernel when passing to the quotient by *all*
    marked radials. Transversality is the output of transverse28, not a
    statement about arbitrary specializations. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
open scoped Matrix
noncomputable section
variable {r a b c : ℕ}

abbrev PairSpace (a b : ℕ) := Fin b → Fin a → ℂ

def pairLift (x : Fin a → ℂ) (y : Fin b → ℂ) :
    ((Fin a → ℂ) × (Fin b → ℂ)) →ₗ[ℂ] PairSpace a b where
  toFun v := lift x v.1 y v.2
  map_add' p q := by funext j i; simp [lift]; ring
  map_smul' d p := by funext j i; simp [lift]; ring

def splitPair (a b : ℕ) :
    (PairIndex a b → ℂ) →ₗ[ℂ] ((Fin a → ℂ) × (Fin b → ℂ)) where
  toFun u := (u ∘ Sum.inl,u ∘ Sum.inr)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev toQuot (x : Fin a → ℂ) (y : Fin b → ℂ) (R : Submodule ℂ (PairSpace a b)) :=
  R.mkQ.comp ((pairLift x y).comp (splitPair a b))

/-- The local pair scaling plane is the exact kernel of passage to
    the all-radial quotient, under the genuine transversality condition. -/
theorem exact_scales (x : Fin a → ℂ) (y : Fin b → ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (R : Submodule ℂ (PairSpace a b))
    (hR : LinearMap.range (pairLift x y) ⊓ R = span ℂ {radial x y}) :
    LinearMap.ker (toQuot x y R) = scales x y := by
  ext u
  rw [toQuot,LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.mem_comap,LinearMap.comp_apply]
  constructor
  · intro hu
    have hw : (pairLift x y) (splitPair a b u) ∈ span ℂ {radial x y} := by
      rw [← hR]
      exact ⟨⟨_,rfl⟩,hu⟩
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hw
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
    have first : u ∘ Sum.inl ∈ span ℂ {x} := by
      apply ((span ℂ {x}).smul_mem_iff (show y j ≠ 0 from hj)).mp
      apply mem_span_singleton.mpr
      refine ⟨d*y j - u (.inr j),?_⟩
      funext l
      have h := congrFun (congrFun hd j) l
      change d * (y j*x l) = y j*u (.inl l)+u (.inr j)*x l at h
      change (d*y j-u (.inr j))*x l = y j*u (.inl l)
      rw [sub_mul,mul_assoc,h,add_sub_cancel_right]
    have second : u ∘ Sum.inr ∈ span ℂ {y} := by
      apply ((span ℂ {y}).smul_mem_iff (show x i ≠ 0 from hi)).mp
      apply mem_span_singleton.mpr
      refine ⟨d*x i - u (.inl i),?_⟩
      funext l
      have h := congrFun (congrFun hd l) i
      change d * (y l*x i) = y l*u (.inl i)+u (.inr l)*x i at h
      change (d*x i-u (.inl i))*y l = x i*u (.inr l)
      rw [sub_mul,mul_assoc,mul_comm (x i) (y l),h,mul_comm (u (.inl i)),
        add_sub_cancel_left,mul_comm]
    obtain ⟨s,hs⟩ := mem_span_singleton.mp first
    obtain ⟨t,ht⟩ := mem_span_singleton.mp second
    refine ⟨(s,t),?_⟩
    funext l
    rcases l with l|l
    · exact congrFun hs l
    · exact congrFun ht l
  · rintro ⟨p,rfl⟩
    have h : span ℂ {radial x y} ≤ R := by rw [← hR]; exact inf_le_right
    apply h
    apply mem_span_singleton.mpr
    refine ⟨p.1+p.2,?_⟩
    funext j i
    simp [scaling,radial,pairLift,splitPair,lift]
    ring

/-- Remove exactly the two scale directions from the affine radical.
    No dim-count assumption on the contact space itself is used. -/
theorem radical_dimension (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (ht : ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0) (t : Fin r)
    (hx : xAt z t ≠ 0) (hy : yAt z t ≠ 0)
    (R : Submodule ℂ (PairSpace a b))
    (hR : LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ R =
      span ℂ {radial (xAt z t) (yAt z t)}) :
    finrank ℂ ((radical z T t).map (toQuot (xAt z t) (yAt z t) R)) + 2 =
      finrank ℂ (radical z T t) := by
  have h := ((toQuot (xAt z t) (yAt z t) R).domRestrict (radical z T t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,exact_scales _ _ hx hy R hR,
    ← (radical z T t).finrank_map_subtype_eq,Submodule.map_comap_subtype,
    inf_of_le_right (scales_in_radical z T ht t),scales_two _ _ hx hy] at h
  exact h

theorem true_survives (z : Marks r a b c → ℂ)
    (hm : ∀ x, Gale.rankC ((rawJac r a b c).map (eval x)) ≤
      Gale.rankC ((rawJac r a b c).map (eval z)))
    (T : TensorIndex a b c → ℂ) (ht : ((rawJac r a b c)ᵀ.map (eval z)).mulVec T = 0)
    (u : Velocity r a b c → ℂ) (hu : ((rawJac r a b c).map (eval z)).mulVec u = 0)
    (t : Fin r) (hx : xAt z t ≠ 0) (hy : yAt z t ≠ 0)
    (hact : (fun i => u (t,.inl i)) ∉ span ℂ {xAt z t})
    (R : Submodule ℂ (PairSpace a b))
    (hR : LinearMap.range (pairLift (xAt z t) (yAt z t)) ⊓ R =
      span ℂ {radial (xAt z t) (yAt z t)}) :
    R.mkQ (actual z t u) ∈ (radical z T t).map (toQuot (xAt z t) (yAt z t) R) ∧
      R.mkQ (actual z t u) ≠ 0 := by
  refine ⟨⟨localPair u t,true_radical z hm T ht u hu t,rfl⟩,?_⟩
  intro he
  have h : localPair u t ∈ LinearMap.ker (toQuot (xAt z t) (yAt z t) R) :=
    LinearMap.mem_ker.mpr he
  rw [exact_scales _ _ hx hy R hR] at h
  obtain ⟨p,hp⟩ := h
  exact hact (mem_span_singleton.mpr ⟨p.1,funext (fun i => congrFun hp (.inl i))⟩)

#print axioms exact_scales
#print axioms radical_dimension
#print axioms true_survives
end
end RectangularH3.FortyEight.Mixed
