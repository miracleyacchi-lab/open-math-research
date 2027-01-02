import U2Incidence79
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3100000
variable {a b c t n z : ℕ} {T:Table}

open Compact (B)
variable {σ:Type}
def Here79 (T:Table) (z:ℕ) (U:Fin a → Submodule ℂ (C b)) (i:Fin a) :=
  ∀ (s:C (T.M i.val)) (x y:ℂ), Slopes s x y →
    Incidence79 (T.K (next59 i).val) (U i) (U (next59 i)) (U (B i))
      (p T z i.val) (T.d i.val) (kept T z i.val) s x y

theorem any_rows79 (room:Room78 T a b z) (lo : 5≤a) (hi : a≤8) (rt : Rate T a b z)
    (P : (i : Fin a) → Fin (T.M i.val) → Fin b → Poly σ)
    (onto : ∀ f : (i : Fin a) → Fin (T.M i.val) → C b, ∃ x, ∀i,evalRows (P i) x=f i) :
    Often (fun y => ∀i : Fin a, Here79 T z (fun j => space (P j) y) i) := by
  have dim : finrank ℂ (C b)=b := by rw [finrank_pi,Fintype.card_fin]
  have cap (i : Fin a) : T.M i.val≤finrank ℂ (C b) := (rt i).1.trans dim.ge
  obtain ⟨U,tr⟩ := arrange (C b) (fun i : Fin a => T.M i.val) cap
  have u (i : Fin a) := single U _ tr i (cap i)
  choose f hf using fun i => chooseBasis (U i) (u i)
  obtain ⟨x,hx⟩ := onto f
  have base (i : Fin a) : space (P i) x=U i := by unfold space;rw [hx,hf]
  have sd := Often.all (fun i => fix_dim (P i) x (by rw [base,u,Fintype.card_fin]))
  have pw := Often.all (fun i => Often.all (fun j => open_pair (P i) (P j) x))
  have tw := Often.all (fun i => open_triple (P i) (P (next59 i)) (P (B i)) x)
  refine (sd.both (pw.both tw)).mono ?_
  rintro y ⟨sy,py,ty⟩
  let V (i : Fin a) := space (P i) y
  have ds (i : Fin a) : finrank ℂ ↥(U i)=finrank ℂ ↥(V i) :=
    (u i).trans ((Fintype.card_fin _).symm.trans (sy i).symm)
  have pairV (i j : Fin a) (ne : i≠j) :
      finrank ℂ ↥(V i ⊓ V j)=T.M i.val+T.M j.val-b := by
    have p := pair U _ tr i j ne (cap i) (cap j)
    rw [dim] at p
    refine Eq.trans (small_inf _ _ _ _ (ds i) (ds j) ?_ ?_) p
    · rw [u,u];exact p
    have e := py i j
    rw [base,base] at e
    exact e
  intro i s v w hs
  have n : i≠next59 i := Ne.symm (cycle59 (by omega) i).2.2.2.1
  have j : i≠B i := Ne.symm (Compact.routes lo hi i).2.2.1
  have k : next59 i≠B i := Ne.symm (Compact.routes lo hi i).2.2.2.1
  obtain ⟨_,slots,three,d,r⟩ := rt i
  have dis := triple U _ tr i _ _ n j k (by rw [dim]; exact three)
  have branch := ty i
  rw [base,base,base,(branch_eq _ _ _).mpr dis,ds,ds (next59 i),ds (B i)] at branch
  have dv := (branch_eq (V i) (V (next59 i)) (V (B i))).mp (le_antisymm (branch_le _ _ _) branch)
  obtain ⟨dk,pk,k0⟩:=room i
  exact incidence79 slots _ _ _ dv ((pairV _ _ n).trans d.symm) (r.trans (pairV _ _ j).ge)
     ((ds i).symm.trans (u i)) dk pk (by rw [pairV _ _ j];exact k0) hs

theorem wired_open79 (room:Room78 T a b z) (lo : 5≤a) (hi : a≤8) (rt : Rate T a b z)
    (u : Idx T a ↪ Fin n) (c : ℕ) :
    Often fun x => ∀ i, Here79 T z (blocks u (Interpolate.val x ((Physical.universal n b c).A))) i := by
  let P := fun (i : Fin a) (j : Fin (T.M i.val)) => (Physical.universal n b c).A (u ⟨i,j⟩)
  have onto (f : (i : Fin a) → Fin (T.M i.val) → C b) :
      ∃ x, ∀i,evalRows (P i) x=f i := by
    let Y : Fin n → C b := Function.extend u (fun j => f j.1 j.2) 0
    let x : Physical.Params n b c → ℂ := Sum.elim (fun j=>Y j.1 j.2) (fun _=>0)
    refine ⟨x,fun i => ?_⟩
    funext j k
    simp [evalRows,P,Physical.universal,x,Y,u.injective.extend_apply]
  exact any_rows79 room lo hi rt P onto

#print axioms any_rows79
#print axioms wired_open79
end
end RectangularH3.U2Jan.High77

