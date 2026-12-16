import Early39Cross

/-!
An entire set of invisible pivot coordinates contributes at least
d times its cardinality of common nullspace to all opposite tests.
The original normal coordinates remain present in the final map.
-/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split Module
noncomputable section
variable {P S : Type} [Fintype P] [Fintype S] {a b R d : ℕ}

set_option maxHeartbeats 1200000 in
theorem invisible (z : Vars (Fin a) (Fin b) (Fin R) → ℂ) (p : P → Fin R)
    (hn : ∀ j, d ≤ finrank ℂ (normal z j)) (T : Finset P) :
    ∃ X : Submodule ℂ (NormalList z p), T.card*d≤finrank ℂ X ∧
      ∀ (m : P → ℂ) (g : S → Fin R), (∀ t∈T, m t=0) → X≤rowK z p m g := by
  classical
  let A := ∀ t : ↥T, ↥(normal z (p t.val))
  let F : A →ₗ[ℂ] NormalList z p :=
    { toFun := fun x j => if h : j∈T then x ⟨j,h⟩ else 0
      map_add' := by
        intro x y
        funext j
        by_cases hj : j∈T <;> simp [hj]
        rfl
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j∈T <;> simp [hj]
        rfl }
  have eval (x : A) (j : ↥T) : F x j.val=x j := by
    simp [F,j.property]
  have inj : Function.Injective F := by
    intro x y h
    funext j
    rw [← eval x j,h,eval]
  refine ⟨LinearMap.range F,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj]
    have le : (∑ _ : ↥T, d) ≤ ∑ t : ↥T, finrank ℂ (normal z (p t.val)) :=
      Finset.sum_le_sum (fun t _ => hn (p t.val))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at le
    unfold A
    rw [Module.finrank_pi_fintype]
    exact le
  intro m g hm
  rintro _ ⟨v,rfl⟩
  change mix z p m (F v) ∈ normalSum z g
  have hzero : mix z p m (F v)=0 := by
    change (∑ j, m j • (F v j).val)=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : j∈T
    · rw [hm j he,zero_smul]
    simp [F,he]
  rw [hzero]
  exact Submodule.zero_mem _

#print axioms invisible
end
end RectangularH3.AxisGraph.Many

/-!
Switch a whole side of a seam, paying for the boundary only.
The final disjointization and distinct-label map preserve the
actual pivot marks, and reuse the argument of AxisSplitLabels
and AxisSplitBlock, now with simultaneous multi-row switches.
-/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Split Module
noncomputable section
variable {I H S P : Type} [Fintype I] [Fintype H] [Fintype S] [Fintype P] [DecidableEq H]
variable {a b d s R h : ℕ}

theorem switch_side (ha : 4 ≤ a) (hb : a ≤ b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=Fintype.card S*d+s) (p : P → Fin R) (M : H → P → ℂ)
    (g : I → H → S → Fin R) (T : Finset H) (h : ∀ i, Feasible a b p M (g i))
    (X Y : Finset P) (hcXY : Fintype.card P-1≤X.card+Y.card)
    (hX : ∀ r, r∉T → ∀ t∈X, M r t=0) (hY : ∀ r, r∈T → ∀ t∈Y, M r t=0)
    (hsize : toll (Fintype.card H*s-(Fintype.card P-1)*d) < Fintype.card I) :
    ∃ i j, i≠j ∧ Feasible a b p M (fun t => if t∈T then g j t else g i t) := by
  classical
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let Z := Vars (Fin a) (Fin b) (Fin R) → ℂ
  let x : Fin a := ⟨0,by omega⟩
  let y : Fin b := ⟨0,by omega⟩
  have hG : Contact.Generic (fun z : Z =>
      ∀ i, GaleDirect (tag (g i) p) (wt M) (Xat z) (Yat z)) :=
    Contact.generic_forall (fun i => generic_gale _ _ (h i))
  have hc : Fintype.card (Fin R) ≤ Fintype.card (Fin a)*Fintype.card (Fin b) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨z,hz,hA,hB⟩ := (hG.and ((generic_anchor x y).and (generic_radial hc))).nonempty
  have hW : finrank ℂ (radSpace z)=Fintype.card S*d+s := by
    rw [radSpace_dim z hB,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  have hn (u : Fin R) : d ≤ finrank ℂ (normal z u) := by
    apply normal_dim_ge z u x y (hA u).1 (hA u).2
    simp only [Fintype.card_fin]
    unfold L at hR
    omega
  let K := fun i t => rowK z p (M t) (g i t)
  have hcod (i : I) (t : H) : finrank ℂ (NormalList z p) ≤ finrank ℂ (K i t)+s :=
    row_cost hW hn p (M t) (g i t) (private_direct (hz i) t)
  obtain ⟨U,hu,hU⟩ := invisible (S:=S) z p hn X
  obtain ⟨V,hv,hV⟩ := invisible (S:=S) z p hn Y
  have hw : Fintype.card H*s ≤ finrank ℂ U+finrank ℂ V+
      (Fintype.card H*s-(Fintype.card P-1)*d) := by
    have hle := Nat.mul_le_mul_right d hcXY
    rw [Nat.add_mul] at hle
    omega
  obtain ⟨i,j,hij,hk⟩ := cut_bridge K T hcod (fun i => stack_zero (hz i)) U V
    (fun i r hr => hU _ _ (hX r hr)) (fun i r hr => hV _ _ (hY r hr)) hw hsize
  refine ⟨i,j,hij,Xat z,Yat z,of_stack (z:=z) ?_ ?_⟩
  · intro t
    by_cases he : t∈T
    · rw [if_pos he]; exact private_direct (hz j) t
    · rw [if_neg he]; exact private_direct (hz i) t
  · intro u hu
    apply hk u
    · intro t htr
      simpa only [if_neg htr] using hu t
    · intro t htr
      simpa only [if_pos htr] using hu t


/-- A uniform exchange theorem at the chosen cost. The row-position
condition only supplies the size of the two invisible sets. -/
def Exchanges (a b fee : ℕ) (p : P → Fin R) (M : H → P → ℂ)
    (J : Type) [Fintype J] : Prop :=
  ∀ (U : Finset (Fin R)) (g : ↥U → H → J → Fin R) (T : Finset H),
    (∀ i, Feasible a b p M (g i)) → ∀ X Y : Finset P,
    Fintype.card P-1≤X.card+Y.card →
    (∀ r, r∉T → ∀ t∈X, M r t=0) → (∀ r, r∈T → ∀ t∈Y, M r t=0) →
    fee < Fintype.card ↥U →
    ∃ i j, i≠j ∧ Feasible a b p M (fun t => if t∈T then g j t else g i t)

variable {fee : ℕ}

omit [DecidableEq H] in
theorem pool_side {g : H → S → Fin R} {p : P → Fin R} {v : Fin R}
    (hn : ¬ Function.Injective (tag g p)) (hv : v ∈ used g p)
    (hsize : Fintype.card H*Fintype.card S + Fintype.card P +
      fee ≤ R+1) :
    fee < Fintype.card ↥(((used g p).erase v)ᶜ) := by
  have hs : (used g p).card < Fintype.card (Pos H S P) := by
    rw [← Finset.card_univ]
    apply lt_of_le_of_ne Finset.card_image_le
    intro he
    have hi := Finset.card_image_iff.mp he
    exact hn (fun _ _ hh => hi (Finset.mem_univ _) (Finset.mem_univ _) hh)
  rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Finset.card_erase_of_mem hv]
  simp only [Pos,Fintype.card_sum,Fintype.card_prod] at hs
  have hpos := Finset.card_pos.mpr (show (used g p).Nonempty from ⟨v,hv⟩)
  omega

theorem grow_side {p : P → Fin R} {M : H → P → ℂ}
    {g : H → S → Fin R} (hp : Function.Injective p) (h : Good a b p M g)
    (hn : ¬ Function.Injective (tag g p)) (hoff : Seamed M)
    (exchange : Exchanges a b fee p M S)
    (hsize : Fintype.card H*Fintype.card S + Fintype.card P +
      fee ≤ R+1) :
    ∃ g' : H → S → Fin R, Good a b p M g' ∧ (used g p).card < (used g' p).card := by
  classical
  obtain ⟨r,k,t,u,hkr,he⟩ := collision hp h.2.1 h.2.2 hn
  obtain ⟨T,hr,hk,X,Y,hcXY,hX,hY⟩ := hoff r k hkr.symm
  let v := g r t
  let B := (used g p).erase v
  let U := Bᶜ
  have hv : v ∈ used g p := used_mem g p (.inl (r,t))
  have hU (j : ↥U) : j.val ∉ B := Finset.mem_compl.mp j.property
  let e (j : ↥U) := Equiv.swap v j.val
  have hfix (j : ↥U) (y : Fin R) (hy : y ∈ B) : e j y=y :=
    Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hy).1 (fun h' => hU j (h' ▸ hy))
  have hfp (j : ↥U) (l : P) : e j (p l)=p l :=
    hfix j _ (Finset.mem_erase.mpr ⟨(h.2.2 r t l).symm,used_mem g p (.inr l)⟩)
  let f (j : ↥U) (i : H) := e j ∘ g i
  obtain ⟨i,j,hij,hF⟩ := exchange U f T
    (fun j => permute h.1 (e j) (hfp j)) X Y hcXY hX hY (pool_side hn hv hsize)
  let g' := fun l => if l∈T then f j l else f i l
  refine ⟨g',⟨hF,?_,?_⟩,?_⟩
  · intro l
    unfold g'
    split <;> exact (Equiv.injective _).comp (h.2.1 l)
  · intro l a w
    have hh (y : ↥U) : f y l a ≠ p w :=
      fun h' => h.2.2 l a w ((e y).injective (h'.trans (hfp y w).symm))
    unfold g'
    split <;> exact hh _
  · have hi : i.val ∈ used g' p := by
      have h1 : g' k u=i.val := by
        simp only [g',if_neg hk,f,Function.comp_apply,← he,e,v,Equiv.swap_apply_left]
      rw [← h1]
      exact used_mem g' p (.inl (k,u))
    have hj : j.val ∈ used g' p := by
      have h1 : g' r t=j.val := by
        simp only [g',if_pos hr,f,Function.comp_apply,e,v,Equiv.swap_apply_left]
      rw [← h1]
      exact used_mem g' p (.inl (r,t))
    have hsub : B ⊆ used g' p := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
      have h1 : tag g' p z=tag g p z := by
        rcases z with ⟨l,a⟩|w
        · change g' l a=g l a
          unfold g'
          split <;> exact hfix _ _ hy
        · rfl
      rw [← h1]
      exact used_mem _ _ _
    have hs := Finset.card_le_card (Finset.insert_subset hi (Finset.insert_subset hj hsub))
    have hn' : i.val ∉ insert j.val B := by
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun hh => hij (Subtype.ext hh),hU i⟩
    rw [Finset.card_insert_of_notMem hn',Finset.card_insert_of_notMem (hU j)] at hs
    have hcard : B.card+1=(used g p).card := Finset.card_erase_add_one hv
    omega

theorem disjointize_side {p : P → Fin R} {M : H → P → ℂ}
    {g : H → S → Fin R} (hp : Function.Injective p) (hf : Good a b p M g) (hoff : Seamed M)
    (exchange : Exchanges a b fee p M S)
    (hsize : Fintype.card H*Fintype.card S + Fintype.card P +
      fee ≤ R+1) :
    ∃ g' : H → S → Fin R, Function.Injective (tag g' p) ∧ Feasible a b p M g' := by
  classical
  let T := Finset.univ.filter (fun v : H → S → Fin R => Good a b p M v)
  have hm (v : H → S → Fin R) : v ∈ T ↔ Good a b p M v := by simp [T]
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image T (fun w => (used w p).card) ⟨g,(hm g).mpr hf⟩
  have hg := (hm v).mp hv
  refine ⟨v,?_,hg.1⟩
  by_contra he
  obtain ⟨w,hw,hwv⟩ := grow_side hp hg he hoff exchange hsize
  exact (not_le_of_gt hwv) (hmax w ((hm w).mpr hw))

theorem block_from_seam {p : P → Fin R} {M : Fin h → P → ℂ}
    {g : Fin h → S → Fin R} (hp : Function.Injective p) (hf : Good a b p M g) (hoff : Seamed M)
    (exchange : Exchanges a b fee p M S)
    (hsize : h*Fintype.card S+Fintype.card P+fee ≤ R+1) :
    Block a b R (h*Fintype.card S+Fintype.card P) h := by
  classical
  obtain ⟨w,hi,x,y,hw⟩ := disjointize_side hp hf hoff exchange (by simpa using hsize)
  let idx : Fin (h*Fintype.card S+Fintype.card P) ≃ Pos (Fin h) S P :=
    Fintype.equivOfCardEq (by simp [Pos])
  intro e
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair e (tag w p ∘ idx)
    e.injective (hi.comp idx.injective)
  have hmark : σ.symm ∘ (tag w p ∘ idx) = e := funext fun i => σ.symm_apply_eq.mpr (hσ i).symm
  have H := gale_relabel (Equiv.refl _) (Equiv.refl _) σ (gale_reindex idx hw)
  rw [hmark] at H
  exact ⟨_,_,_,H⟩

theorem block_side (ha : 4 ≤ a) (hb : a ≤ b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=Fintype.card S*d+s) {p : P → Fin R} {M : Fin h → P → ℂ}
    {g : Fin h → S → Fin R} (hp : Function.Injective p) (hf : Good a b p M g) (hoff : Seamed M)
    (hsize : h*Fintype.card S+Fintype.card P+toll (h*s-(Fintype.card P-1)*d) ≤ R+1) :
    Block a b R (h*Fintype.card S+Fintype.card P) h := by
  refine block_from_seam hp hf hoff ?_ hsize
  intro U f T ht X Y hxy hx hy hc
  exact switch_side ha hb hR hE p M f T ht X Y hxy hx hy
    (by simpa only [Fintype.card_fin] using hc)

#print axioms block_from_seam
#print axioms switch_side
#print axioms block_side
end
end RectangularH3.AxisGraph.Many
