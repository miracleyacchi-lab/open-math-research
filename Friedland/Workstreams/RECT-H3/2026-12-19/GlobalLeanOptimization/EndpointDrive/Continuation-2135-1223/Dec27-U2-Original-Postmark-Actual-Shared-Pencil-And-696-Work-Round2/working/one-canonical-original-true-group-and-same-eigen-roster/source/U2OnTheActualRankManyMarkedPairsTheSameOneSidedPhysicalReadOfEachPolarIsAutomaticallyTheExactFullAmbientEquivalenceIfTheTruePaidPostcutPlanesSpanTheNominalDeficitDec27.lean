import U2EachActualOwnerCostsAtMostTheOriginalAPlusBMinusTwoOnTheSharedMarkAnnihilatorEvenAtDegenerateFiniteFieldMarksDec26R5
namespace RectangularH3.Gale
open RawArbitraryFieldDimensionDec26 Module LinearMap Submodule
noncomputable section
/-- The reverse direction of the physical chart need not be reconstructed
by manufacturing arbitrary tensor coefficients. At its actual critical rank
the unaugmented full kernel has dimension at least E, every genuine owner
has dimension at least d, and its already injective common read lands in a
d-plane. Thus EVERY cut d-plane is the exact image. If those selected planes
span the E-dimensional physical chart then the very same common read, on the
whole unaugmented nodal space, is the required coordinate equivalence.
No separately supplied ambient rank, surjectivity or polar equality. -/
theorem u2_the_same_forward_read_on_the_actual_source_polar_of_each_selected_mark_recovers_the_whole_unaugmented_nodal_kernel_and_the_exact_individual_postcut_planes_without_a_reverse_constructor_dec27
 {K V I:Type*}[Field K][AddCommGroup V][Module K V][FiniteDimensional K V][Nonempty I]
 {a b r E d:ℕ}(a2:2≤a)(b2:2≤b)(size:r+E=a*b)(dif:E=d+(a+b-2))(dimV:finrank K V=E)
 (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(lab:I→Fin r)(read:Bank K a b→ₗ[K]V)
 (W:I→Submodule K V)(wd:∀i,finrank K (W i)=d)(spans:(⨆i,W i)=⊤)
 (maps:∀i,∀F∈both x y (lab i),read F∈W i)
 (each:∀i,∀F∈both x y (lab i),read F=0→F=0):
 finrank K (full x y)=E ∧
 ∃iso:(full x y)≃ₗ[K]V,(∀F,iso F=read F.val) ∧
 ∀i,((both x y (lab i)).comap (full x y).subtype).map iso.toLinearMap=W i:=by
 classical
 let N:=full x y
 let T(i:I):=both x y (lab i)
 let L(i:I):T i→ₗ[K]V:=read.comp (T i).subtype
 have into(i:I):range (L i)≤W i:=by rintro z ⟨t,rfl⟩;exact maps i t.val t.property
 have faithful(i:I):Function.Injective (L i):=by
  intro v w eq
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply each i (v-w).val (v-w).property
  change read (v.val-w.val)=0
  exact (map_sub read _ _).trans (sub_eq_zero.mpr eq)
 have card:finrank K (Bank K a b)=a*b:=by
  rw [show finrank K (Bank K a b)=∑ _j:Fin b,finrank K (Fin a→K) from Module.finrank_pi_fintype K]
  simp [mul_comm]
 have eq0:=(allmarks x y).finrank_range_add_finrank_ker
 change finrank K (range (allmarks x y))+finrank K N=finrank K (Bank K a b) at eq0
 have cap:finrank K (range (allmarks x y))≤r:=by simpa using Submodule.finrank_le (range (allmarks x y))
 have minN:E≤finrank K N:=by omega
 have small(i):finrank K N≤finrank K (T i)+(a+b-2):=each_actual_marked_raw_owner_costs_at_most_the_true_seam_inside_the_actual_global_rank_annihilator_dec26 a2 b2 x y (lab i)
 have rk(i):finrank K (range (L i))=finrank K (T i):=finrank_range_of_inj (faithful i)
 have image(i):range (L i)=W i:=by
  apply Submodule.eq_of_le_of_finrank_le (into i)
  have bound:=small i;rw [rk,wd];omega
 have dim(i):finrank K (T i)=d:=(rk i).symm.trans (by rw[image,wd])
 let i0:I:=Classical.choice inferInstance
 have actual:finrank K N=E:=by have hi:=small i0;rw[dim] at hi;omega
 let run:N→ₗ[K]V:=read.comp N.subtype
 have cover:range run=⊤:=by
  apply top_unique
  rw [←spans]
  apply iSup_le;intro i
  rw [←image]
  rintro z ⟨v,rfl⟩
  exact ⟨⟨v.val,v.property.1⟩,rfl⟩
 have onto:Function.Surjective run:=LinearMap.range_eq_top.mp cover
 let iso:=LinearEquiv.ofBijective run ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (actual.trans dimV.symm)).mpr onto,onto⟩
 refine ⟨actual,iso,fun _=>rfl,fun i=>?_⟩
 rw [←image]
 ext v
 constructor
 · rintro ⟨w,hw,rfl⟩
   exact ⟨⟨w.val,hw⟩,rfl⟩
 · rintro ⟨w,rfl⟩
   exact ⟨⟨w.val,w.property.1⟩,w.property,rfl⟩
end
end RectangularH3.Gale
