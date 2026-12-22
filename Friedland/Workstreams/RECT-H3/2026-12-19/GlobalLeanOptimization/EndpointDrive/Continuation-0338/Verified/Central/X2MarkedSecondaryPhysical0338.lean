import X2MarkedExtendedFrame0338
import X2StarlessWave2253
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k B Q T I H U C : Type*} [Field k] [Infinite k]
  [Fintype B] [Fintype Q] [Fintype T] [Fintype U] [Fintype C] [Fintype I]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "F" => (B ⊕ (Q ⊕ T))
local notation "Dom" => (F → k)

omit [Infinite k] in
/-- An ordinary extra column is outside any basic supported span,
and extending by this column preserves the old transverse kernel. -/
private theorem extra_disjoint0338 {E : Type*} [AddCommGroup E] [Module k E]
    (p : E →ₗ[k] k) (W S : Submodule k E)
    (hW : W ≤ LinearMap.ker p) (hS : S ≤ LinearMap.ker p)
    (h : Disjoint S W) (z : E) (hz : p z=1) :
    Disjoint S (W ⊔ k ∙ z) := by
  apply Submodule.disjoint_def.mpr
  intro x hs hx
  obtain ⟨w,hw,v,hv,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hv
  have hs0 : p x=0 := hS hs
  have hw0 : p w=0 := hW hw
  have hv0 : p v=0 := by
    have hE := congrArg p he
    rw [map_add,hw0,hs0,zero_add] at hE
    exact hE
  have hz0 : p (t • z)=0 := by rw [ht,hv0]
  have ht0 : t=0 := by simpa [map_smul,hz] using hz0
  have hv' : v=0 := by rw [←ht,ht0,zero_smul]
  subst v
  rw [hv',add_zero] at he
  exact Submodule.disjoint_def.mp h x hs (he ▸ hw)

omit [Infinite k] in
private theorem stripe_map0338 {E V D : Type*} [AddCommGroup E] [Module k E]
    [AddCommGroup V] [Module k V]
    (Y : E →ₗ[k] V) (ord : E) (diff : D → E)
    (hd : LinearIndependent k diff)
    (ho : ord ∉ Submodule.span k (Set.range diff))
    (hKer : Disjoint (LinearMap.ker Y) (Submodule.span k (Set.range diff) ⊔ k ∙ ord)) :
    LinearIndependent k (fun j : Option D => j.elim (Y ord) (fun d => Y (diff d))) := by
  let u : Option D → E := fun j => j.elim ord diff
  have hu : LinearIndependent k u := (linearIndependent_option (K:=k) (v:=u)).mpr ⟨hd,ho⟩
  let P := Submodule.span k (Set.range diff) ⊔ k ∙ ord
  have hup (j : Option D) : u j∈P := by
    cases j with
    | none =>
      have hle : (k ∙ ord : Submodule k E) ≤ P := le_sup_right
      exact hle (Submodule.mem_span_singleton_self ord)
    | some d =>
      have hle : Submodule.span k (Set.range diff) ≤ P := le_sup_left
      exact hle (Submodule.subset_span ⟨d,rfl⟩)
  let v : Option D → P := fun j => ⟨u j,hup j⟩
  have hv : LinearIndependent k v := hu.of_comp P.subtype
  have hf : Function.Injective (Y.comp P.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hKer (x:E) hx x.2)
  have hmap := hv.map' (Y.comp P.subtype) (LinearMap.ker_eq_bot.mpr hf)
  have he : (Y.comp P.subtype) ∘ v =
      (fun j : Option D => j.elim (Y ord) (fun d => Y (diff d))) := by
    funext j
    cases j <;> rfl
  rwa [he] at hmap

/-- Marked secondary j with its literal mass waves: choose one receiver
projection and retain incoming W, routine derivatives, un-killed starred
derivatives, and maximal basic image. Unlike the older starless-only H₀
the ordinary starred column and its derivative bank use the same map. -/
theorem x2_plain_marked_secondary_physical0338
    (Ui : Submodule k H) (P : H →ₗ[k] (I→k))
    (s : F → k) (s₀ : k) (tstar : T) (v : U⊕C → B → k)
    (hv : LinearIndependent k v)
    (hsep : ∀ b : B,s (.inl b) ≠ s₀)
    (hsepStar : ∀ b : B,s (.inl b) ≠ s (.inr (.inr tstar)))
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hRoom : Fintype.card (U⊕C)+1≤finrank k (I→k))
    (hK : finrank k (I→k)≤finrank k Dom)
    (hSmall : Fintype.card U≤finrank k Dom-finrank k (I→k)) :
    let basicLift : (B→k) →ₗ[k] Dom :=
      {toFun := fun f=>Sum.elim f (fun _=>0)
       map_add' := fun _ _ => by funext i; cases i <;> simp
       map_smul' := fun _ _ => by funext i; cases i <;> simp}
    let W := span k (Set.range (basicLift ∘ v))
    let w₀ := ownerWave0453 (Q:=Q) (S:=T) (fun l=>s (.inl l)) s₀ ∘ v
    let wstar := ownerWave0453 (Q:=Q) (S:=T) (fun l=>s (.inl l)) (s (.inr (.inr tstar))) ∘ v
    let W₀ := span k (Set.range w₀)
    let Wstar := span k (Set.range wstar)
    let S := span k (Set.range (wstar ∘ Sum.inl))
    Disjoint S W → Disjoint S W₀ →
    finrank k (Dom ⧸ W) ≤ finrank k (H ⧸ Ui) →
    ∃ J : Dom→ₗ[k] H, Function.Injective J ∧ Function.Surjective (P.comp J) ∧
      LinearMap.ker (Ui.mkQ.comp J)=W ∧ Disjoint (P.comp J).ker W ∧
      Disjoint (P.comp J).ker W₀ ∧ (P.comp J).ker⊓Wstar=S ∧
      finrank k (basicLift.range.map (P.comp J)) =
        min (finrank k (I→k)) (finrank k basicLift.range-finrank k S) ∧
      (∀ q : Q,LinearIndependent k (fun o : Option (U⊕C) => o.elim
        ((P.comp J) (ownerCoordinate0453 (.inr (.inl q))))
        (fun j=>(P.comp J) (w₀ j)))) ∧
      LinearIndependent k (fun o : Option C => o.elim
        ((P.comp J) (ownerCoordinate0453 (.inr (.inr tstar))))
        (fun j=>(P.comp J) (wstar (.inr j)))) := by
  classical
  intro basicLift W w₀ wstar W₀ Wstar S hSW hS0 hDim
  let WC := span k (Set.range (wstar ∘ Sum.inr))
  let m := finrank k Dom-finrank k (I→k)
  let A := basicLift.range
  let ev (l : Q⊕T) : Dom →ₗ[k] k := LinearMap.proj (R:=k) (φ:=fun _ : F => k) (.inr l)
  let ord (l : Q⊕T) : Dom := ownerCoordinate0453 (.inr l)
  have hOrd (l : Q⊕T) : ev l (ord l)=1 := by simp [ev,ord,ownerCoordinate0453]
  have hW₀ (l : Q⊕T) : W₀ ≤ LinearMap.ker (ev l) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ownerWave0453 _ _ (v j) (.inr l)=0
    simp [ownerWave0453,ownerCoordinate0453]
  have hWs (l : Q⊕T) : Wstar ≤ LinearMap.ker (ev l) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ownerWave0453 _ _ (v j) (.inr l)=0
    simp [ownerWave0453,ownerCoordinate0453]
  have hS : S≤Wstar := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨.inl j,rfl⟩
  have hC : WC≤Wstar := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span ⟨.inr j,rfl⟩
  have hSB : S≤A := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨fun b => wstar (.inl j) (.inl b),?_⟩
    funext l
    cases l with
    | inl b => rfl
    | inr l =>
      have hm := hWs l (subset_span (R:=k) (s:=Set.range wstar) ⟨.inl j,rfl⟩)
      change wstar (.inl j) (.inr l)=0 at hm
      exact hm.symm
  have hW : finrank k W ≤ Fintype.card (U⊕C) := finrank_range_le_card (R:=k) (basicLift ∘ v)
  have h0 : finrank k W₀ ≤ Fintype.card (U⊕C) := finrank_range_le_card (R:=k) w₀
  have hs : finrank k Wstar ≤ Fintype.card (U⊕C) := finrank_range_le_card (R:=k) wstar
  have hSd : finrank k S ≤ m := (finrank_range_le_card (R:=k) (wstar ∘ Sum.inl)).trans hSmall
  have hM : m+finrank k (I→k)=finrank k Dom := by dsimp[m]; omega
  have hLI0 : LinearIndependent k w₀ := x2_starless_wave_independent2253 s s₀ v hv hsep
  have hLIs : LinearIndependent k wstar := x2_starless_wave_independent2253 s _ v hv hsepStar
  have hSC : Disjoint S WC := (linearIndependent_sum.mp hLIs).2.2
  let tests : Q⊕Unit → Submodule k Dom := Sum.elim
    (fun q=>W₀⊔k ∙ ord (.inl q)) (fun _=>Wstar⊔k ∙ ord (.inr tstar))
  have hTD (i : Q⊕Unit) : finrank k (tests i)≤Fintype.card (U⊕C)+1 := by
    have aux (l : Q⊕T) : finrank k (k∙ord l)=1 :=
      finrank_span_singleton (by intro h; have h' := hOrd l; rw [h,map_zero] at h'; exact zero_ne_one h')
    rcases i with q|u
    · change finrank k (W₀ ⊔ k∙ord (.inl q) : Submodule k Dom)≤_
      have h := Submodule.finrank_add_le_finrank_add_finrank W₀ (k∙ord (.inl q))
      rw [aux] at h
      omega
    · change finrank k (Wstar ⊔ k∙ord (.inr tstar) : Submodule k Dom)≤_
      have h := Submodule.finrank_add_le_finrank_add_finrank Wstar (k∙ord (.inr tstar))
      rw [aux] at h
      omega
  have hTests (i : Q⊕Unit) : finrank k (S ⊔ tests i : Submodule k Dom)+(m-finrank k S)≤finrank k Dom := by
    have ht := hTD i
    have h := Submodule.finrank_add_le_finrank_add_finrank S (tests i)
    omega
  obtain ⟨J,hJ,hY,_,hQ,hNW,hN₀,hNs,hB,hT⟩ :=
    x2_marked_extended_frame0338 Ui P W W₀ Wstar S A m tests hP hDim (by omega)
      hS hSB hSW hS0 (by omega) (by omega) (by omega) hSd hTests
  let N := (P.comp J).ker
  have hDis₀ : Disjoint N W₀ := disjoint_iff.mpr hN₀
  have hW₀Dis (q : Q) : Disjoint N (W₀⊔k∙ord (.inl q)) := by
    have hDis := extra_disjoint0338 (ev (.inl q)) W₀ S (hW₀ _) (hS.trans (hWs _))
      hS0 (ord (.inl q)) (hOrd _)
    exact disjoint_iff.mpr ((hT (.inl q)).trans hDis.eq_bot)
  have hCsDis : Disjoint N (WC⊔k∙ord (.inr tstar)) := by
    have hDis := extra_disjoint0338 (ev (.inr tstar)) WC S (hC.trans (hWs _))
      (hS.trans (hWs _)) hSC (ord (.inr tstar)) (hOrd _)
    apply Submodule.disjoint_def.mpr
    intro x hxN hx
    have h1 : x∈N⊓tests (.inr ()) := ⟨hxN,(sup_le_sup hC le_rfl) hx⟩
    rw [hT (.inr ())] at h1
    exact Submodule.disjoint_def.mp hDis x h1.1 hx
  refine ⟨J,hJ,hY,hQ,hNW,hDis₀,hNs,hB,?_,?_⟩
  · intro q
    apply stripe_map0338 (P.comp J) (ord (.inl q)) w₀ hLI0
    · intro h
      have h' : ev (.inl q) (ord (.inl q))=0 := hW₀ _ h
      rw [hOrd] at h'
      exact one_ne_zero h'
    · exact hW₀Dis q
  · have hLI := (linearIndependent_sum.mp hLIs).2.1
    apply stripe_map0338 (P.comp J) (ord (.inr tstar)) (wstar ∘ Sum.inr) hLI
    · intro h
      have h' : ev (.inr tstar) (ord (.inr tstar))=0 := hWs _ (hC h)
      rw [hOrd] at h'
      exact one_ne_zero h'
    · exact hCsDis

#print axioms x2_plain_marked_secondary_physical0338
end RectangularH3.X2
