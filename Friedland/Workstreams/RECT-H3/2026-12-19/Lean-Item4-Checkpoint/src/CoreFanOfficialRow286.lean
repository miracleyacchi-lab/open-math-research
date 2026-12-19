import CoreFanOfficialReserve282
import CoreFanRosterRow286

/-! The first selector row now reaches the actual official h=q record
with no unverified receipts for other rows. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module
noncomputable section
variable {A C : ℕ} {r : Fin 6} {e : FanVertex230 × FanVertex230}

theorem fan_roster_dominance_row286
    (he : e ∈ fanEdges230 (fanVertices230 r))
    (cert : ∀ k ∈ fanRowKeys230 r, fanRankGate234 k)
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    Contact.Generic (fun w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ =>
      let D := fanRosterGeometry234 he w
      let k := fanHeight230 r+2
      ∃ L : Fin (fanFirst230 r) → Matrix (Col149 (fanWidth234 (A:=A) (C:=C) e))
          (Out149 (fanQuotient234 r e)) ℂ,
        (∀ i : Fin (fanFirst230 r), i.val < k →
          L i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1) ∧
        ∀ (κ : Type) [Fintype κ]
          (E : LinearMap.range (graphProject154 (markedProject156 D L k)) ≃ₗ[ℂ] (κ → ℂ))
          (f : MvPolynomial κ ℂ), f ≠ 0 →
          ∃ z ∈ coreGraphImage156 D L k, eval (E z) f ≠ 0) := by
  apply ((fan_roster_graph_row286 he cert valid).and (fan_roster_ordered_row286 he cert valid)).mono
  intro w ⟨⟨hRad,hKer,hSurj,_⟩,hValid,hRank⟩
  let D := fanRosterGeometry234 he w
  apply core_actual_dominance156 D _ hRad hKer hSurj _
  · intro i hi
    apply fan_global_mark_inj253 D i
    intro g
    exact (hValid g).2.2.2 i hi
  · intro g h B hB
    have he := ordered_mem_raw_kernel151 D g h B hB
    have hz := hRank g h (he.trans (Matrix.mulVec_zero _).symm)
    funext l d
    exact congrFun hz (l,d)

theorem fan_common_base_row286 (r : Fin 6) (B d E : ℕ)
    (heq : E=(fanHeight230 r-1)*B+d) (hi : d≤B) (lo : r.val=5 → B≤4*d)
    (cert : ∀ k ∈ fanRowKeys230 r, fanRankGate234 k)
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h))
    (seed : ∀ u ∈ fanVertices230 r, ∀ hu : fanDim230 r u ≤ fanFirst230 r*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 r*u.1-fanDim230 r u)
          (fanFirst230 r) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 r)).mulVec)) :
    Nonempty (FanCommonBase267 r B E) := by
  let e := fanBracket231 r B d
  have he : e ∈ fanEdges230 (fanVertices230 r) := (fan_bracket231 r B d hi lo).1
  obtain ⟨A,C,_,_,hw,hQ,hm,_⟩ := fan_multiplicities231 r B d E heq hi lo
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨w,hSpan,L,hLeft,hDense⟩ := ((fan_roster_prefix257 (A:=A) (C:=C) he seed).and
    (fan_roster_dominance_row286 (A:=A) (C:=C) he cert valid)).nonempty
  refine ⟨⟨e,he,A,C,Fintype.equivFinOfCardEq ?_,Fintype.equivFinOfCardEq ?_,
    Fintype.equivFinOfCardEq ?_,w,hSpan,L,hLeft,hDense⟩⟩
  · exact (fan_size_sum237 e Prod.fst).trans hw
  · exact (fan_size_sum237 e (fanDim230 r)).trans hQ
  · exact (fan_size_sum237 e (fun u => fanFirst230 r*u.1-fanDim230 r u)).trans hm


theorem fan_row_zero_seed286 :
    ∀ u ∈ fanVertices230 0, ∀ hu : fanDim230 0 u ≤ fanFirst230 0*u.1,
      Contact.Generic (fun z : CoreMarkIndex226 (fanFirst230 0*u.1-fanDim230 0 u)
          (fanFirst230 0) u.1 → ℂ =>
        Function.Surjective (fanFramePrefix256 ((coreMarkFrame226
          (fanCanonicalPivot234 _ _ _ hu)).map (eval z)) (fanHead257 0)).mulVec) := by
  intro u hu h
  simp [fanVertices230] at hu
  rcases hu with rfl|rfl|rfl
  · exact Certificate01W200.prefix250
  · exact Certificate05W200.prefix250
  · exact Certificate09W200.prefix250

theorem fan_actual_common_zero286 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)

    (hrow : fanChooseRow235 q b = 0) :
    let r := fanChooseRow235 q b
    let B := b-(q+2)
    let k := fanHeight230 r+2
    let p := fanFirst230 r
    let T := B / fanHeight230 r
    fanHeight230 r=q ∧ Nonempty (FanCommonBase267 r B (deficit a b c)) ∧
      k≤T ∧ T*fanHeight230 r≤B ∧ p<a ∧
      ∀ mark : Fin k ↪ Fin p, Nonempty (ReserveCell192 mark ↪ Fin (a-p) × Fin (T-k)) := by
  obtain ⟨hr,hE,hB,hN⟩ := fan_actual_equal235 s ha ha' hb hc he hq hh
  let r := fanChooseRow235 q b
  let ℓ : ℝ := L a b
  let Q : ℝ := (deficit a b c : ℕ)/ℓ
  let U : ℝ := ℓ/((c:ℝ)-ℓ)
  have hℓn : 0<L a b := by unfold L; omega
  have hℓ : 0<ℓ := by dsimp [ℓ]; exact_mod_cast hℓn
  have hEQ : Q*ℓ=(deficit a b c:ℝ) := div_mul_cancel₀ _ hℓ.ne'
  have hreal : (3:ℝ)*b < Q*ℓ := by
    rw [hEQ]
    exact_mod_cast he
  obtain ⟨⟨_,hU⟩,hQ,_,hShape⟩ := coreFan_critical_input198 s ha hb hc
  have hSel := coreFan_real_selection198 (by exact_mod_cast ha) (by exact_mod_cast ha')
    (by exact_mod_cast hb) hShape hreal hQ hU
  change (q:ℤ)=⌈Q+max 0 (U-1)⌉ at hq
  dsimp only at hSel
  rw [← hq] at hSel
  have hInt : 3*(q:ℤ)-2<(a:ℤ)+1 := by exact_mod_cast hSel.2.2.1
  have hqA : 3*q-2≤a := by omega
  have hq₂ : q≤8 := by exact_mod_cast hSel.2.1
  have hq₁ : 4≤q := by
    have h : ∀ r : Fin 6, 4≤fanHeight230 r := by decide +kernel
    rw [← hr]
    exact h r
  have hRes := fan_reserve_actual268 (a:=a) (b:=b) (q:=q) (by omega) hb hq₁ hq₂ hqA
  have hB0 : Nonempty (FanCommonBase267 r (b-(q+2)) (deficit a b c)) := by
    have hr0 : r = 0 := hrow
    let B := b-(q+2)
    let d (i : Fin 6) := deficit a b c-(fanHeight230 i-1)*B
    change deficit a b c = (fanHeight230 r-1)*B + d r at hE
    change d r ≤ B at hB
    change r.val = 5 → B≤4*d r at hN
    rw [hr0] at hE hB hN ⊢
    exact fan_common_base_row286 0 _ _ _ hE hB hN
      fan_row_zero_cert286 fan_row_zero_valid286 fan_row_zero_seed286
  refine ⟨hr,hB0,?_⟩
  dsimp only at hRes ⊢
  rw [hr] at hRes ⊢
  exact hRes

theorem fan_official_ready_zero286 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (hrow : fanChooseRow235 q b = 0) :
    Nonempty (FanReadyRecord282 (fanChooseRow235 q b) (b-(q+2)) (deficit a b c) a) := by
  obtain ⟨hr,⟨W⟩,hT,cap,_,hextra⟩ := fan_actual_common_zero286 s ha ha' hb hc he hq hh hrow
  let r := fanChooseRow235 q b
  let B := b-(q+2)
  have hqu : q≤8 := by
    have h : ∀ r : Fin 6, fanHeight230 r≤8 := by decide +kernel
    rw [←hr]
    exact h r
  have hB : 0<B := by dsimp [B]; omega
  have hdiv : (deficit a b c+B-1)/B < q+1 := by
    dsimp [B]
    rw [hh]
    exact Nat.lt_succ_self q
  have hE := (Nat.div_lt_iff_lt_mul hB).mp hdiv
  rw [Nat.add_mul,one_mul] at hE
  have hp : q≤fanFirst230 r := by
    have h : ∀ r : Fin 6, fanHeight230 r≤fanFirst230 r := by decide +kernel
    rw [←hr]
    exact h r
  have hbound : deficit a b c≤fanFirst230 r*B :=
    (show deficit a b c≤q*B by omega).trans (Nat.mul_le_mul_right _ hp)
  obtain ⟨extra⟩ := hextra (fanMark269 r)
  exact fan_ready_from_common282 W hT cap extra hbound

#print axioms fan_official_ready_zero286
end
end RectangularH3.FortyEight.SmallWide
