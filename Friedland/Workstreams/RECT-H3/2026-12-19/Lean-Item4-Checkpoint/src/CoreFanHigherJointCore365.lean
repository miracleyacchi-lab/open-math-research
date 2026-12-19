import CoreFanHigherGraphTransport364

/-! The full marked graph of an arbitrary direct-sum candidate can be
approached while preserving its first h planes exactly. On the last plane
one tests the guard at the normalized probe, then selects a genuine
simple-spectrum path without leaving the same physical chart. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
noncomputable section

abbrev HigherMarked365 (m : ℕ) := Option (Option (Fin m))
abbrev HigherJointIndex365 (m d : ℕ) (Q : Type) :=
  HigherMarked365 m × Q × Fin (d+1)
abbrev HigherCoreSpace365 (m d D : ℕ) := (Fin m → HigherV216 ℂ d) × (Fin D→ℂ)

def higherDonorPlane365 {m d D : ℕ} (i : Fin m) :
    HigherV216 ℂ d →ₗ[ℂ] HigherCoreSpace365 m d D :=
  (LinearMap.single ℂ (fun _ : Fin m => HigherV216 ℂ d) i).prod 0

def higherCandidatePlane365 {m d D : ℕ}
    (F Z : HigherV216 ℂ d →ₗ[ℂ] HigherCoreSpace365 m d D) :
    HigherMarked365 m → HigherV216 ℂ d →ₗ[ℂ] HigherCoreSpace365 m d D :=
  fun j => Option.elim j Z (fun k => Option.elim k F higherDonorPlane365)

def higherMarkedRow365 {m : ℕ} : HigherMarked365 m → HigherRows213 (Option (Fin m)) m :=
  fun j => Option.elim j (higherLastRow214 none m) (fun k => higherOldRow214 k m)

def higherAllMarkedGraph365 {m d : ℕ} {Q : Type} [Fintype Q]
    (R : HigherMarked365 m → Matrix Q Q ℂ) (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (M : HigherMarked365 m → Matrix Q (Fin (d+1)) ℂ) : HigherJointIndex365 m d Q → ℂ :=
  fun j => higherChartRead359 (R j.1) (P j.1) (M j.1) j.2.1 j.2.2

def higherPhysicalRow365 {I Q : Type} [DecidableEq I] {d : ℕ}
    (f : (I → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ)) (i : I) :
    HigherV216 ℂ d →ₗ[ℂ] (Q→ℂ) :=
  f.comp (LinearMap.single ℂ (fun _ : I => HigherV216 ℂ d) i)

theorem higherJointCore365 [IsAlgClosed ℂ] {m d D : ℕ} {Q : Type} [Fintype Q]
    (iso : (HigherGraphOut364 m d D → ℂ) ≃ₗ[ℂ] (Q→ℂ))
    (F Z : HigherV216 ℂ d →ₗ[ℂ] HigherCoreSpace365 m d D)
    (hF : Function.Surjective (higherProjection211 F))
    (hZ : Function.Surjective (higherProjection211 Z))
    (inj : ∀ i, Function.Injective ((higherBlock211 F i).comp (higherProjection211 F).ker.subtype))
    (R : HigherMarked365 m → Matrix Q Q ℂ) (P : HigherMarked365 m → Matrix (Fin (d+1)) Q ℂ)
    (guard : MvPolynomial (HigherJointIndex365 m d Q) ℂ)
    (hp : ∀ j, (P j * LinearMap.toMatrix' ((higherPhysicalQuotient364 iso).toLinearMap.comp
      (higherCandidatePlane365 F Z j))).det≠0)
    (hg : eval (higherAllMarkedGraph365 R P (fun j => LinearMap.toMatrix'
      ((higherPhysicalQuotient364 iso).toLinearMap.comp (higherCandidatePlane365 F Z j)))) guard ≠ 0) :
    ∃ (f : (HigherRows213 (Option (Fin m)) m → HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ)),
      HigherAllProducts213 f ∧
      Function.Surjective (fun v : Option (Fin m) → HigherV216 ℂ d =>
        ∑ i, f (Pi.single (higherOldRow214 i m) (v i))) ∧
      (∀ j, (P j * LinearMap.toMatrix' (higherPhysicalRow365 f (higherMarkedRow365 j))).det≠0) ∧
      (∀ i : Option (Fin m), LinearMap.range (higherPhysicalRow365 f (higherOldRow214 i m)) =
        LinearMap.range ((higherPhysicalQuotient364 iso).toLinearMap.comp
          (higherCandidatePlane365 F Z (.some i)))) ∧
      eval (higherAllMarkedGraph365 R P
        (fun j => LinearMap.toMatrix' (higherPhysicalRow365 f (higherMarkedRow365 j)))) guard≠0 := by
  classical
  let O := higherPhysicalQuotient364 iso
  let M (j : HigherMarked365 m) := LinearMap.toMatrix'
    (O.toLinearMap.comp (higherCandidatePlane365 F Z j))
  obtain ⟨E,hBase⟩ := higherFirstBase_products216 F hF inj
  obtain ⟨e,probe,_hr,hProbe⟩ := higher_endpoint_probe356 F Z hF hZ E
  let N := higherEndpointPhysicalPoly364 iso E (higherProjection211 F)
  have hN : N.map (eval probe) = LinearMap.toMatrix' ((O.toLinearMap.comp Z).comp e.toLinearMap) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change ((higherEndpointPhysicalPoly364 iso E (higherProjection211 F)).map (eval probe)).mulVecLin v =
      (LinearMap.toMatrix' ((O.toLinearMap.comp Z).comp e.toLinearMap)).toLin' v
    rw [higherEndpointPhysicalPoly_eval364,Matrix.toLin'_toMatrix']
    exact (congrArg O (hProbe v)).symm
  have hNchart : higherChartRead359 (R none) (P none) (N.map (eval probe)) =
      higherChartRead359 (R none) (P none) (M none) := by
    rw [hN]
    exact (higherChartBasis364 (R none) (P none) (O.toLinearMap.comp Z) e).1
  have hNpivot : (P none * N.map (eval probe)).det≠0 := by
    rw [hN]
    exact (higherChartBasis364 (R none) (P none) (O.toLinearMap.comp Z) e).2.mpr (hp none)
  let Cpt (pt : HigherEndpointIndex210 (Fin m) d → ℂ) (j : HigherMarked365 m) :=
    Option.elim j (N.map (eval pt)) (fun i => M (.some i))
  let read pt := higherAllMarkedGraph365 R P (Cpt pt)
  let A := (P none).map C * N
  let den := A.det
  let q (j : HigherJointIndex365 m d Q) :=
    Option.elim j.1 den (fun _ => 1)
  let p (j : HigherJointIndex365 m d Q) :=
    Option.elim j.1 (((R none).map C * N * A.adjugate :
      Matrix Q (Fin (d+1)) (MvPolynomial (HigherEndpointIndex210 (Fin m) d) ℂ)) j.2.1 j.2.2)
      (fun i => C (higherChartRead359 (R (.some i)) (P (.some i)) (M (.some i)) j.2.1 j.2.2))
  have hDet (v : HigherEndpointIndex210 (Fin m) d → ℂ) :
      eval v den = (P none * N.map (eval v)).det := by
    change eval v A.det = _
    rw [(eval v).map_det]
    change (((P none).map C * N).map (eval v)).det = _
    have he : ((P none).map C).map (eval v) = P none := by ext i j; simp
    rw [Matrix.map_mul,he]
  have hd : eval probe den≠0 := by
    rw [hDet]
    exact hNpivot
  have hq (j : HigherJointIndex365 m d Q) : eval probe (q j)≠0 := by
    rcases j with ⟨i,a,b⟩
    cases i
    · exact hd
    · simp [q]
  have hrat (pt : HigherEndpointIndex210 (Fin m) d → ℂ) (ht : eval pt den≠0)
      (j : HigherJointIndex365 m d Q) : eval pt (q j) * read pt j = eval pt (p j) := by
    rcases j with ⟨i,a,b⟩
    cases i
    · change eval pt den * higherChartRead359 (R none) (P none) (N.map (eval pt)) a b = _
      rw [mul_comm]
      exact (eq_div_iff ht).mp (higherChartEval359 (R none) (P none) N pt a b).2.symm
    · simp [p,q,read,higherAllMarkedGraph365,Cpt]
  have hRead : read probe = higherAllMarkedGraph365 R P M := by
    funext j
    rcases j with ⟨i,a,b⟩
    cases i
    · change higherChartRead359 (R none) (P none) (N.map (eval probe)) a b = _
      rw [hNchart]
      rfl
    · rfl
  obtain ⟨G,_hG,hGgood⟩ := higher_guard_pullback358 guard read p q den probe hd hq hrat
    (by rw [hRead]; exact hg)
  have hG : G≠0 := by intro h; exact _hG (by simp [h])
  obtain ⟨pt,hpt,hRows,hEnd⟩ := higher_endpoint_fixed358 F E hBase G hG
  let rows := higherOneMarkedRows214 (higherFirstBase216 F E) none (higherDonor216 m)
    (higherEndpointChanges216 (higherEndpointOrigin216 F E) pt) m
  let f := O.toLinearMap.comp rows
  let act (j : HigherMarked365 m) := higherPhysicalRow365 f (higherMarkedRow365 j)
  have heq (j : HigherMarked365 m) :
      ∃ u : HigherV216 ℂ d ≃ₗ[ℂ] HigherV216 ℂ d,
        act j = (O.toLinearMap.comp (higherCandidatePlane365 F Z j)).comp u.toLinearMap ∨
        j=none := by
    cases j with
    | none => exact ⟨LinearEquiv.refl _ _,Or.inr rfl⟩
    | some i =>
      cases i with
      | none =>
        refine ⟨LinearEquiv.refl _ _,Or.inl ?_⟩
        apply LinearMap.ext
        intro v
        change O (rows (Pi.single (higherOldRow214 none m) v)) = O (F v)
        dsimp only [rows]
        rw [higherOneMarked_retains_old214,higherFirstBase_extra216]
      | some i =>
        refine ⟨E i,Or.inl ?_⟩
        apply LinearMap.ext
        intro v
        change O (rows (Pi.single (higherOldRow214 (.some i) m) v)) =
          O ((Pi.single i (E i v) : Fin m → HigherV216 ℂ d),0)
        dsimp only [rows]
        rw [higherOneMarked_retains_old214,higherFirstBase_old216]
  have hActN : LinearMap.toMatrix' (act none) = N.map (eval pt) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (LinearMap.toMatrix' (act none)).toLin' v =
      ((higherEndpointPhysicalPoly364 iso E (higherProjection211 F)).map (eval pt)).mulVecLin v
    rw [Matrix.toLin'_toMatrix',higherEndpointPhysicalPoly_eval364]
    exact congrArg O (hEnd v)
  have hpLast : (P none * N.map (eval pt)).det≠0 := by
    have hd' := (hGgood pt hpt).1
    rw [hDet] at hd'
    exact hd'
  refine ⟨f,higherProducts_postEquiv218 rows O hRows,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := (O.surjective.comp (higherFirstBase_onto353 F E hF)) y
    refine ⟨v,?_⟩
    change (∑ i, O (rows (Pi.single (higherOldRow214 i m) (v i))))=y
    rw [←map_sum]
    have hsum : (∑ i, rows (Pi.single (higherOldRow214 i m) (v i))) =
        higherFirstBase216 F E v := by
      simp only [rows,higherOneMarked_retains_old214,higherRowSum352]
    rw [hsum]
    exact hv
  · intro j
    change (P j * LinearMap.toMatrix' (act j)).det≠0
    cases j with
    | none => rw [hActN]; exact hpLast
    | some i =>
      obtain ⟨u,hu|hu⟩ := heq (.some i)
      · rw [hu]
        exact (higherChartBasis364 (R (.some i)) (P (.some i))
          (O.toLinearMap.comp (higherCandidatePlane365 F Z (.some i))) u).2.mpr (hp (.some i))
      · cases hu
  · intro i
    obtain ⟨u,hu|hu⟩ := heq (.some i)
    · change LinearMap.range (act (.some i)) = _
      rw [hu]
      exact higherNormalizedImage215 _ u
    · cases hu
  · have hAgraph : higherAllMarkedGraph365 R P (fun j => LinearMap.toMatrix' (act j)) = read pt := by
      funext z
      rcases z with ⟨j,a,b⟩
      change higherChartRead359 (R j) (P j) (LinearMap.toMatrix' (act j)) a b = _
      cases j with
      | none => rw [hActN]; rfl
      | some i =>
        obtain ⟨u,hu|hu⟩ := heq (.some i)
        · rw [hu,(higherChartBasis364 _ _ _ u).1]
          rfl
        · cases hu
    rw [hAgraph]
    exact (hGgood pt hpt).2

#print axioms higherJointCore365
end
end RectangularH3.FortyEight.SmallWide
