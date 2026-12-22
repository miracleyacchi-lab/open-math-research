import X2PaperAmbientReceiver0225
import X2JointFrameAvoidance0245
namespace RectangularH3.X2
open Module Submodule Matrix MvPolynomial LinearMap RectangularH3.EarlyTransport46
variable {K : Type} [Field K] [Infinite K]

/-- True simultaneous three physical banks on the same original variables;
the labels u, next u, out u remain literal. -/
theorem x2_ordinary_bank_witness0338 {a b R : ℕ} (ha : 0<a) (G : Equiv.Perm (Fin a))
    (u : Fin a)
    (hn : u≠finRotate a u) (ho : u≠(G.trans (finRotate a)) u)
    (hno : finRotate a u≠(G.trans (finRotate a)) u)
    (hD : ∀v,2≤balancedOwner100 a R v+balancedOwner100 a R (finRotate a v)-b)
    (hDout : ∀v,balancedOwner100 a R v+balancedOwner100 a R (finRotate a v)-b <
        b-balancedOwner100 a R ((G.trans (finRotate a)) v)) :
    let M := balancedOwner100 a R
    let next := finRotate a
    let out := G.trans next
    ∃ x : (Σ v : Fin a,Fin b × Fin (M v))→K,
      let U v := ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) v).map (eval x)).mulVecLin.range
      (∀ v,finrank K (U v)=M v) ∧
      U u ⊔ U (next u)=⊤ ∧ U u ⊔ U (out u)=⊤ ∧
      Disjoint (U u⊓U (next u)) (U u⊓U (out u)) := by
  classical
  intro M next out
  obtain ⟨hm,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  let H := Fin b→K
  have hH : finrank K H=b := (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin _)
  have hExists (v : Fin a) : ∃ U : Submodule K H, finrank K U=M v := by
    obtain ⟨U,_,hU,_⟩ := extend_prescribed_intersections_0245 (⊥ : Submodule K H)
      (fun _ : Unit => (⊥ : Submodule K H)) (M v) (by
        intro k
        change finrank K ↥((⊥ : Submodule K H) ⊔ ⊥)+M v≤finrank K H
        rw [sup_bot_eq,finrank_bot,zero_add,hH]
        exact hm v)
    exact ⟨U,by simpa only [finrank_bot,zero_add] using hU⟩
  choose U₀ hU₀ using hExists
  let U := U₀ u
  have hU : finrank K U=M u := hU₀ u
  obtain ⟨V,hV⟩ := U.exists_isCompl
  have hfV := Submodule.finrank_add_eq_of_isCompl hV
  rw [hU,hH] at hfV
  have hVle : finrank K V≤M (next u) := by
    have hp := hPair u (next u)
    change b≤M u+M (next u) at hp
    omega
  obtain ⟨VN,hVsub,hVN,_⟩ := extend_prescribed_intersections_0245 V
    (fun _ : Unit => (⊥ : Submodule K H)) (M (next u)-finrank K V) (by
      intro k
      change finrank K ↥(V⊔(⊥ : Submodule K H))+(M (next u)-finrank K V)≤finrank K H
      rw [sup_bot_eq,Nat.add_sub_of_le hVle,hH]
      exact hm (next u))
  have hNd : finrank K VN=M (next u) := by rwa [Nat.add_sub_of_le hVle] at hVN
  have hNt : VN⊔U=⊤ := by
    apply top_unique
    rw [←hV.symm.sup_eq_top]
    exact sup_le_sup_right hVsub U
  obtain ⟨VO,hOt,hOd,_,_,hDis⟩ :=
    x2_paper_same_receiver_banks2159 ha G u U VN hNt hD hDout hU hNd
  let UU v := if v=u then U else if v=next u then VN else if v=out u then VO else U₀ v
  have hUUu : UU u=U := by unfold UU; rw [if_pos rfl]
  have hUUn : UU (next u)=VN := by unfold UU; rw [if_neg (Ne.symm hn),if_pos rfl]
  have hUUo : UU (out u)=VO := by unfold UU; rw [if_neg (Ne.symm ho),if_neg (Ne.symm hno),if_pos rfl]
  have hDim (v : Fin a) : finrank K (UU v)=M v := by
    by_cases hi:v=u
    · subst v; rw [hUUu]; exact hU
    by_cases hn':v=next u
    · subst v; rw [hUUn]; exact hNd
    by_cases ho':v=out u
    · subst v; rw [hUUo]; exact hOd
    have h : UU v=U₀ v := by unfold UU; rw [if_neg hi,if_neg hn',if_neg ho']
    rw [h]
    exact hU₀ v
  obtain ⟨x,hx⟩ := x2_ambient_literal_read0225 UU hDim
  refine ⟨x,?_,?_,?_,?_⟩
  · intro v
    change finrank K ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) v).map (eval x)).mulVecLin.range = _
    rw [hx]
    exact hDim v
  · change ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) u).map (eval x)).mulVecLin.range ⊔
      ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (next u)).map (eval x)).mulVecLin.range = _
    rw [hx,hx,hUUu,hUUn,sup_comm]
    exact hNt
  · change ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) u).map (eval x)).mulVecLin.range ⊔
      ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (out u)).map (eval x)).mulVecLin.range = _
    rw [hx,hx,hUUu,hUUo,sup_comm]
    exact hOt
  · change Disjoint
      (((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) u).map (eval x)).mulVecLin.range ⊓
      ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (next u)).map (eval x)).mulVecLin.range)
      (((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) u).map (eval x)).mulVecLin.range ⊓
      ((x2LiteralOwnerMatrix0225 (m:=M) (b:=b) (out u)).map (eval x)).mulVecLin.range)
    rw [hx,hx,hx,hUUu,hUUn,hUUo]
    exact hDis
#print axioms x2_ordinary_bank_witness0338
end RectangularH3.X2
