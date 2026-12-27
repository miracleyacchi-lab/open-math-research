import U2RealOwnerSubspaceOnBothExactReadingsOfTheSamePhysicalParameters1225
import U2SameComplexPhysicalAnchorOnTheSelectedOwnerPlanesAsRequired1719
namespace RectangularH3.Gale
open Matrix Module MvPolynomial LinearMap Submodule
open scoped BigOperators Classical
noncomputable section
/-- At the actual small-chart owner pivot of V24 §6.108, any family
of genuine d-planes in the selected H-spaces can be cut out by ONE
original shared raw L array. The columnwise iff holds on every actual
H-vector, not just on the dimensions or a single output. One may assign
both the sending and the additional receiving groups at once. The
remaining owner labels have no imposed constraints. Spectrum regularity
is a separate subsequent open condition, NOT assumed to already hold
for this exact chosen L. -/
theorem u2_the_exact_same_raw_anchored_L_array_cuts_out_every_actual_local_sender_and_additional_receiver_d_plane_at_the_original_small_owner_pivot_dec27
 {B H n u d E:ℕ}(hH:H=d+u)(e:Fin n↪Fin (B+1))
 (v:Fin (B+1)→ℂ)(ω:M2OwnerVars6592135 (B+1) H→ℂ)
 (p:(Unit⊕Fin H)↪Fin (B+1))(o:Fin E≃M2OwnerOut6592135 (B+1) H)
 (hp:IsUnit (((u2SmallActualFM1357.map (eval ω)).submatrix p _root_.id).det))
 (g:Fin (B+1)→ℂ)(hg:(∑j,g j)=1)(W:Fin n→Submodule ℂ (Fin E→ℂ)):
 let A:=fun i:Fin n=>Matrix.of fun (j:M2OwnerOut6592135 (B+1) H)(h:Fin H)=>eval ω (m2PhysOwnerGen6592135 v (e i) h j)
 let C:=fun i=>(A i).submatrix o _root_.id
 let F:=fun i:Fin n=>Matrix.of fun (j:Fin (B+1))(h:Fin H)=>ω (.inr (j,h))-ω (.inr (e i,h))
 (∀i,W i≤range (C i).mulVecLin)→(∀i,finrank ℂ (W i)=d)→
 ∃z:U2CutRaw1314 B u 0→ℂ,∀(i:Fin n)(x:Fin H→ℂ),
    (C i)*ᵥx∈W i ↔ ∀l:Fin u,∑j,(g j+eval z (u2RawCutVector1314 (.inl l) (e i) j))*((F i)*ᵥx) j=0:=by
 classical
 intro A C F includeW dim
 have both(i:Fin n):Function.Injective (A i).mulVec ∧ Function.Injective (F i).mulVec ∧
   ∀x,((F i)*ᵥx) (e i)=0:=u2_native_owner_graph_and_its_literal_R_are_both_injective1409 v ω (e i) p hp
 have ci(i):Function.Injective (C i).mulVec:=by
  intro x y h;apply (both i).1;funext j
  simpa only [C,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id_eq,o.apply_symm_apply] using congrFun h (o.symm j)
 let T:=fun i=>range (F i).mulVecLin
 choose S sdim iffW using fun i=>u2_rado_plane_on_the_same_owner_parameters1409
    (C i).mulVecLin (F i).mulVecLin (ci i) (both i).2.1 (W i) (includeW i)
 have tc(i):finrank ℂ (T i)=d+u:=by
  calc
   _=finrank ℂ (Fin H→ℂ):=finrank_range_of_inj (both i).2.1
   _=H:=by simp
   _=d+u:=hH
 have tz(i)(R:T i):R.val (e i)=0:=by obtain ⟨x,h⟩:=R.property;rw [←h];exact (both i).2.2 x
 obtain ⟨z,real⟩:=u2_original_shared_raw_for_just_selected_Rado_planes1414 e T tc tz S
  (fun i=>(sdim i).trans (dim i)) g hg
 exact ⟨z,fun i x=>(iffW i x).trans (real i ⟨(F i)*ᵥx,x,rfl⟩).symm⟩
end
end RectangularH3.Gale
