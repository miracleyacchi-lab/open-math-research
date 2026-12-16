import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Third-axis derivatives of a single word cost only H local quotient
    tangents. The movement of all r labels factors through the *same*
    linear map on the H-dimensional span, not through r distinct maps. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {r H w : ℕ}

def compatible31 (S : Submodule 𝕜 V) (T : Fin r → Submodule 𝕜 V)
    (Y : Fin r → V) : Submodule 𝕜 (Fin r → V) where
  carrier := {v | (∀ i, v i ∈ T i) ∧
    ∃ D : V →ₗ[𝕜] (V ⧸ S), ∀ i, D (Y i) = S.mkQ (v i)}
  zero_mem' := ⟨fun i => (T i).zero_mem,0,fun _ => (map_zero S.mkQ).symm⟩
  add_mem' := by
    rintro u v ⟨hu,D,hd⟩ ⟨hv,E,he⟩
    exact ⟨fun i => (T i).add_mem (hu i) (hv i),D+E,fun i => by simp [hd,he]⟩
  smul_mem' := by
    rintro t u ⟨hu,D,hd⟩
    exact ⟨fun i => (T i).smul_mem t (hu i),t • D,fun i => by simp [hd]⟩

theorem word_motion31 (S : Submodule 𝕜 V) (T : Fin r → Submodule 𝕜 V)
    (Y : Fin r → V) (hY : Submodule.span 𝕜 (Set.range Y) = S)
    (hS : finrank 𝕜 S = H) (hw : ∀ i, finrank 𝕜 ((T i).map S.mkQ) ≤ w) :
    finrank 𝕜 (compatible31 S T Y) ≤ H*w + ∑ i, finrank 𝕜 (T i ⊓ S : Submodule 𝕜 V) := by
  classical
  obtain ⟨κ,e,he,hb,hi⟩ := exists_linearIndependent' 𝕜 Y
  let _ : Fintype κ := Fintype.ofInjective e he
  rw [← hb] at hY
  have hk : Fintype.card κ = H := by
    rw [← hS,← hY,finrank_span_eq_card hi]
  let W := compatible31 S T Y
  let U := fun j => (T (e j)).map S.mkQ
  let f : W →ₗ[𝕜] (∀ j, U j) := LinearMap.pi fun j =>
    (S.mkQ.comp ((LinearMap.proj (e j)).comp W.subtype)).codRestrict _
      (fun v => ⟨_,v.property.1 _,rfl⟩)
  have hR : finrank 𝕜 (LinearMap.range f) ≤ H*w := by
    have h := (LinearMap.range f).finrank_le
    rw [finrank_pi_fintype] at h
    apply h.trans
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun j _ => hw (e j))
    simp [hk]
  let K := LinearMap.ker f
  have h (v : K) (i) : v.val.val i ∈ (T i ⊓ S : Submodule 𝕜 V) := by
    refine ⟨v.val.property.1 i,?_⟩
    obtain ⟨D,hD⟩ := v.val.property.2
    have hker : Submodule.span 𝕜 (Set.range Y) ≤ LinearMap.ker D := by
      rw [← hb]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [Function.comp_apply,hD]
      exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp v.property) j)
    apply (Submodule.Quotient.mk_eq_zero S).mp
    exact (hD i).symm.trans (LinearMap.mem_ker.mp
      (hker (Submodule.subset_span (Set.mem_range_self i))))
  let g : K →ₗ[𝕜] (∀ i, ↥(T i ⊓ S : Submodule 𝕜 V)) := LinearMap.pi fun i =>
    ((LinearMap.proj i).comp (W.subtype.comp K.subtype)).codRestrict _ (fun v => h v i)
  have hg : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun huv i)
  have hK := LinearMap.finrank_le_finrank_of_injective hg
  rw [finrank_pi_fintype] at hK
  exact f.finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add hR hK)

#print axioms word_motion31
end
end RectangularH3.FortyEight

/-! A single nonzero relation and its third-mark derivatives give a
    *strict* moving bound. No general-position of the local planes. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {r c H w : ℕ}

theorem word_targets31 (S : Submodule 𝕜 V) (Y : Fin r → V)
    (hY : Submodule.span 𝕜 (Set.range Y) = S) (hS : finrank 𝕜 S = H)
    (P : Submodule 𝕜 (Fin c → V)) (hp : ∀ i k, Pi.single k (Y i) ∈ P) :
    c*H ≤ finrank 𝕜 P := by
  classical
  have h (k : Fin c) : S ≤ P.comap (LinearMap.single 𝕜 (fun _ : Fin c => V) k) := by
    rw [← hY]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hp i k
  let f : (Fin c → S) →ₗ[𝕜] (Fin c → V) :=
    LinearMap.pi fun k => S.subtype.comp (LinearMap.proj k)
  have hf (x) : f x ∈ P := by
    have he : f x = ∑ k : Fin c, Pi.single k (x k).val := by
      funext j
      simp [f,Finset.sum_apply,Pi.single_apply]
    rw [he]
    exact P.sum_mem fun k _ => h k (x k).property
  have hi : Function.Injective (f.codRestrict P hf) := by
    intro x y he
    funext k
    exact Subtype.ext (congrFun (congrArg Subtype.val he) k)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype] at hle
  simpa [hS] using hle

theorem word_charge31 (S : Submodule 𝕜 V) (T : Fin r → Submodule 𝕜 V)
    (Y : Fin r → V) (hY : Submodule.span 𝕜 (Set.range Y) = S)
    (hS : finrank 𝕜 S = H) (hw : ∀ i, finrank 𝕜 ((T i).map S.mkQ) ≤ w)
    (hy : Y ≠ 0) (ht : ∀ i, Y i ∈ T i)
    (A : (Fin r → V) →ₗ[𝕜] (Fin c → V)) (hA : A Y = 0)
    (hd : ∀ i k, ∃ v ∈ compatible31 S T Y, A v = Pi.single k (Y i)) :
    c*H < H*w + ∑ i, finrank 𝕜 (T i ⊓ S : Submodule 𝕜 V) := by
  let W := compatible31 S T Y
  let F := A.domRestrict W
  have hm : Y ∈ W := by
    refine ⟨ht,0,?_⟩
    intro i
    symm
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      (by rw [← hY];exact Submodule.subset_span (Set.mem_range_self i))
  have hker : LinearMap.ker F ≠ ⊥ := by
    intro he
    have h : (⟨Y,hm⟩ : W) ∈ LinearMap.ker F := LinearMap.mem_ker.mpr hA
    rw [he,Submodule.mem_bot] at h
    exact hy (congrArg Subtype.val h)
  have hk : 0 < finrank 𝕜 (LinearMap.ker F) := Nat.pos_of_ne_zero
    (fun he => hker (Submodule.finrank_eq_zero.mp he))
  have hr : c*H ≤ finrank 𝕜 (LinearMap.range F) := by
    apply word_targets31 S Y hY hS
    intro i k
    obtain ⟨v,hv,he⟩ := hd i k
    exact ⟨⟨v,hv⟩,he⟩
  refine lt_of_lt_of_le ?_ (word_motion31 S T Y hY hS hw)
  change c*H < finrank 𝕜 W
  have h := F.finrank_range_add_finrank_ker
  omega

#print axioms word_targets31
#print axioms word_charge31
end
end RectangularH3.FortyEight
