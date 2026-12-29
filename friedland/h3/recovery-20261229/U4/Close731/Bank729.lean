import Offer725
namespace RectangularH3.Upper.Move
open PaperPencil SharedSpine Matrix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 70000
noncomputable section

/-- Order-free version of Bank29.offer91. Both sides have to fit the k marks.
    The second axis never has to be longer than the first. -/
theorem bank729 {a b r j : ℕ} (hj:0<j) (ka:j+1<a) (kb:j+1≤b) (rr:r≤a*b) (q:Fin b→ℕ)
    (totalQ:(∑i,q i)=a*b-r+(j+1)) (positive:∀i,0<q i) (fit:Plan a b j q)
    (mark:Fin (j+1)↪Fin r) (O:Type) :
    Paper721ActualWholeAliasedBank1753 a b r O (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark := by
  classical
  have bo:1<b:=by omega
  let k:=j+1
  let P:=Fin k
  let T:=Fin (a-k)
  have qa (v:Fin b) : q v≤a:=by
    obtain ⟨p,U,V,_,_,_,_,_,cost⟩:=fit v
    let i:Fin b:=if v.val=0 then ⟨1,bo⟩ else ⟨0,by omega⟩
    have ne:i≠v:=by intro eq;have h:=congrArg Fin.val eq;unfold i at h;split at h <;> simp only at h <;> omega
    have :=(cost i ne).2.2.2.2.1
    omega
  let node:Fin b↪ℂ:=⟨fun i=>(i.val:ℂ),fun _ _ h=>Fin.ext (Nat.cast_inj.mp h)⟩
  let y:Matrix (Fin b) P ℂ:=fun s i=>node s ^ i.val
  obtain ⟨g,gys⟩:=wide_u6_true_equations_of_fixed_marks1213 (LinearMap.range y.mulVecLin)
  have da:Fintype.card (P ⊕ T)=a:=by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega
  let e (v:Fin b):Fin (a-q v) ⊕ Fin (q v) ≃ P ⊕ T:=
    Fintype.equivOfCardEq (by rw [da,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.sub_add_cancel (qa v)])
  have share:=wide_u6_shared_original_F_x_all_true_tests1253 da q qa e g
  let X (v:Fin b):=Fin (a-q v)→P ⊕ T→ℂ
  suffices per:∀ell:Fin b, ∃ (F:Matrix (Fin (q ell)) (P ⊕ T) ℂ) (ext:∀i:Fin b,i≠ell→X i),
      Function.Surjective F.mulVec ∧ (∀i ne,LinearIndependent ℂ (ext i ne)) ∧
      ∀x:∀i:Fin b,X i,(∀i ne,x i=ext i ne)→Function.Injective
        (wideU6PhysicalTests1201 (N:=Σ i:Fin b, Fin (a-q i)) Sigma.fst ell (fun m=>x m.fst m.snd) F g).mulVec by
    obtain ⟨F,bas,sur,pass⟩:=share per
    have rk:=Nat.sub_add_cancel rr
    obtain ⟨_,⟨oy⟩⟩:=wide_u6_reindex_original_sigma_without_padding1303 rk q qa totalQ
    obtain ⟨ord,em⟩:=wide_u6_original_roster_preserves_every_prescribed_mark1319 rk q qa totalQ mark
    let ea:P ⊕ T ≃ Fin a:=Fintype.equivOfCardEq (da.trans (Fintype.card_fin a).symm)
    let eb:Fin (b-k) ⊕ P ≃ Fin b:=Fintype.equivOfCardEq (by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin];omega)
    have yi:=wide_u6_true_common_Y_marks_injective1307 kb node
    obtain ⟨yb,inside⟩:=wide_u6_basis_with_original_marks_and_actual_complement1307 kb node
    exact wide_u6_true_all_output_frame_gives_native_every_q_without_derivative_oracle1443
      ea eb ord mark em eb oy.symm y yi yb (fun i=>funext (inside i)) g gys F sur bas pass
  intro ell
  obtain ⟨p,U,V,ep,eu,ev,pt,ut,cost⟩:=fit ell
  obtain ⟨C,dir,cp,scalar,vector⟩:=RectangularH3.Bank29.labels91 hj ell p U V ep eu ev
    (fun i ne=>(cost i ne).2.2.1) pt (fun i ne=>(cost i ne).1) ut node
  let zz (i:Fin b) (t:U i) : Fin (q ell)→ℂ:=match dir t.val i with
    | some d => Pi.single d 1
    | none => 0
  obtain ⟨F,ext,onto,cover⟩:=RectangularH3.Bank29.exterior91 ka bo q ell (positive ell) C U V
    (fun i ne=>by rw [cp i];exact cost i ne) zz
  refine ⟨F,ext,onto,fun i ne=>(cover i ne).1,?_⟩
  intro x fixed
  refine wide_u6_true_physical_matrix_injective1217 (M:=fun i=>Fin (a-q i)) ell (Fin.last j)
    (LinearMap.range y.mulVecLin) g gys (fun m=>x m.fst m.snd) F (fun s i=>s∈C i)
    (fun t d i=>t∈V i ∨ t∈U i ∧ dir t i=some d) scalar vector ?_ ?_ ?_
  · intro s i mem m
    have ne : i≠ell:=by
      intro e;subst i
      have h:=Finset.card_pos.mpr (show (C ell).Nonempty from ⟨s,mem⟩)
      rw [cp,ep] at h;omega
    change x i m (.inl s)=0
    rw [fixed i ne];exact (cover i ne).2.1 s mem m
  · intro t d i h m nz
    have ne:i≠ell:=by intro e;subst i;simp [eu,ev] at h
    change x i m (.inr t)≠0 at nz
    rw [fixed i ne] at nz
    rcases h with mem|⟨mem,hd⟩
    · exact (nz ((cover i ne).2.2.1 t mem m)).elim
    refine ⟨1,one_ne_zero,?_⟩
    change F *ᵥ x i m=Pi.single d 1
    rw [fixed i ne,(cover i ne).2.2.2.1 t mem m nz]
    simp [zz,hd]
  intro i ne Y
  obtain ⟨B,lam,interp⟩:=(cover i ne).2.2.2.2 Y
  refine ⟨B,lam,fun s=>?_⟩
  dsimp only
  rw [fixed i ne]
  exact interp s
#print axioms bank729
end
end RectangularH3.Upper.Move
