import U2Open77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

variable {b : ℕ}
theorem branch_le (U V H : Submodule ℂ (C b)) :
    finrank ℂ ↥(branches U V H) ≤ finrank ℂ ↥U+(finrank ℂ ↥V+finrank ℂ ↥H) := by
  have q := (U.map (fork 1 1)).finrank_sup_add_finrank_inf_eq
    (V.map (fork 1 0) ⊔ H.map (fork 0 1))
  rw [fork_rank U _ _ (.inl rfl),split_rank] at q
  exact le_trans (Nat.le_add_right _ _) q.le

theorem small_inf (A B A' B' : Submodule ℂ (C b))
    (ad : finrank ℂ ↥A=finrank ℂ ↥A') (bd : finrank ℂ ↥B=finrank ℂ ↥B')
    (size : finrank ℂ ↥(A ⊓ B)=finrank ℂ ↥A+finrank ℂ ↥B-b)
    (open0 : finrank ℂ ↥(A ⊔ B)≤finrank ℂ ↥(A' ⊔ B')) :
    finrank ℂ ↥(A' ⊓ B')=finrank ℂ ↥(A ⊓ B) := by
  have x := A.finrank_sup_add_finrank_inf_eq B
  have y := A'.finrank_sup_add_finrank_inf_eq B'
  have h := Submodule.finrank_le (A' ⊔ B')
  rw [finrank_pi,Fintype.card_fin] at h
  omega

open CentralPlan
open Compact (B)
open Repeat (Poly)
variable {a z : ℕ} {σ : Type} {T : Table}

theorem any_rows (lo : 5≤a) (hi : a≤8) (rt : Rate T a b z)
    (P : (i : Fin a) → Fin (T.M i.val) → Fin b → Poly σ)
    (onto : ∀ f : (i : Fin a) → Fin (T.M i.val) → C b, ∃ x, ∀i,evalRows (P i) x=f i) :
    Often (fun y => ∀i : Fin a, Here T z (fun j => space (P j) y) i) := by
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
  exact incidence slots _ _ _ dv ((pairV _ _ n).trans d.symm) (r.trans (pairV _ _ j).ge)
     ((ds i).symm.trans (u i)) hs

#print axioms any_rows
end
end RectangularH3.U2Jan.High77
