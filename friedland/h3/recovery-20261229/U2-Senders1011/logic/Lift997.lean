import Border49
open Module
noncomputable section
namespace RectangularH3.U2Sector40
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {V P N X Y : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [Fintype P] [Fintype N] [DecidableEq P]

/-- A fixed linear combination in a quotient can be lifted at all the marked
labels while forcing one relation. The unmarked spaces pay for that relation. -/
theorem compensate997 (T:P→Submodule ℂ V) (j:N↪P)
    (q:V→ₗ[ℂ]Y) (full:∀i,(q.domRestrict (T (j i))).range=⊤)
    (cover:((Finset.univ.image j)ᶜ).sup T=⊤) (A:N→X→ₗ[ℂ]Y) :
    ∃ F:P→X→ₗ[ℂ]V,(∀i x,F i x∈T i) ∧ (∀x,∑i,F i x=0) ∧
      ∀i,q.comp (F (j i))=A i := by
  classical
  choose l hl using fun i=>LinearMap.exists_rightInverse_of_surjective _ (full i)
  let B (i:N):X→ₗ[ℂ]V:=(T (j i)).subtype.comp ((l i).comp (A i))
  let C:P→X→ₗ[ℂ]V:=Function.extend j B 0
  have cj (i:N):C (j i)=B i:=j.injective.extend_apply _ _ _
  have ci (i:P) (x:X): C i x ∈ T i:=by
    by_cases h:∃k,j k=i
    · obtain ⟨k,rfl⟩:=h
      rw[cj]
      exact (l k (A k x)).property
    rw [show C i=0 from Function.extend_apply' (f:=j) (g:=B) (e':=0) i h]
    exact (T i).zero_mem
  let S:Submodule ℂ (P→V):={
    carrier:={v|(∀i,v i∈T i) ∧ ∀k,v (j k)=0}
    zero_mem':=⟨fun i=>(T i).zero_mem,fun _=>rfl⟩
    add_mem':=by
      intro a b h g
      exact ⟨fun i=>(T i).add_mem (h.1 i) (g.1 i),
        fun k=>by rw[Pi.add_apply,h.2,g.2,zero_add]⟩
    smul_mem':=by
      intro c a h
      exact ⟨fun i=>(T i).smul_mem c (h.1 i),fun k=>by rw [Pi.smul_apply,h.2,smul_zero]⟩ }
  let W:S→ₗ[ℂ]V:={
    toFun:=fun v=>∑i,v.val i
    map_add':=by intro v w; simp only [Submodule.coe_add,Pi.add_apply,Finset.sum_add_distrib]
    map_smul':=by intro a v; simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,
      Finset.smul_sum,RingHom.id_apply] }
  have top:W.range=⊤:=by
    apply top_unique
    rw [←cover]
    apply Finset.sup_le
    intro i hi v hv
    have ne:∀ k,j k≠i:=by
      intro k eq
      exact Finset.mem_compl.mp hi (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq⟩)
    have mem:(Pi.single i v:P→V)∈S:=by
      refine ⟨?_,fun k=>by rw[Pi.single_eq_of_ne (ne k)]⟩
      intro h
      by_cases a:h=i
      · subst h;rw[Pi.single_eq_same];exact hv
      rw [Pi.single_eq_of_ne a]
      exact (T h).zero_mem
    exact ⟨⟨_,mem⟩,by change ∑k,(Pi.single i v:P→V) k=v;simp[Pi.single_apply]⟩
  obtain ⟨I,inv⟩:=LinearMap.exists_rightInverse_of_surjective _ top
  let R:X→ₗ[ℂ]S:=I.comp (∑i,C i)
  let D (i:P):X→ₗ[ℂ]V:=(LinearMap.proj i).comp (S.subtype.comp R)
  refine ⟨fun i=>C i-D i,fun i x=>(T i).sub_mem (ci i x) ((R x).property.1 i),?_,?_⟩
  · intro x
    have e:=DFunLike.congr_fun inv ((∑i,C i) x)
    change ∑i,D i x=(∑i,C i) x at e
    simp only [LinearMap.sub_apply,Finset.sum_sub_distrib,e,LinearMap.sum_apply,sub_self]
  intro i
  apply LinearMap.ext
  intro x
  have z:D (j i) x=0:=(R x).property.2 i
  rw [LinearMap.comp_apply,LinearMap.sub_apply,z,sub_zero,cj]
  exact DFunLike.congr_fun (hl i) (A i x)

end RectangularH3.U2Sector40
