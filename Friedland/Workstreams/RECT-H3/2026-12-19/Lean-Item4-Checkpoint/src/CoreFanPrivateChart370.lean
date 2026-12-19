import CoreFanPrivateBasis344
import CoreFanNormalizedGraph199

/-! Identify the private graph chart with the intrinsic chart of the
checked roster. Recover the full selected private record using only
invertible changes of the private input bases and no change of scalar
coordinates or of the underlying physical configuration. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {G : Type} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

abbrev FanSelected346 (p k : ℕ) := {i : Fin p // i.val < k}

def fanRestrict346 : CoreArray154 n q p →ₗ[ℂ]
    FanPrivate344 (FanSelected346 p k) (Out149 q) (Col149 n) where
  toFun A i := Matrix.of fun d j => A i.val j d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fan_private_project_restrict346 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (A : CoreArray154 n q p) :
    fanRestrict346 (k:=k) (graphProject154 (markedProject156 D L k) A) =
      fanPrivateProject344 (fun i : FanSelected346 p k =>
        markedMatrix156 (flatCore156 (seedCore156 D)) i.val)
        (fun i => L i.val) (fanRestrict346 A) := by
  ext i d j
  simp only [fanRestrict346]
  change (markedProject156 D L k i.val) (A i.val j) d =
    ((markProjMatrix156 D L i.val) * Matrix.of (fun d j => A i.val j d)) d j
  rw [markedProject156,if_pos i.property]
  rfl

def fanPrivateChart346 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (k : ℕ) :
    LinearMap.range (graphProject154 (n:=n) (markedProject156 D L k)) ≃ₗ[ℂ]
      LinearMap.range (fanPrivateProject344 (fun i : FanSelected346 p k =>
        markedMatrix156 (flatCore156 (seedCore156 D)) i.val) (fun i => L i.val)) := by
  let Q := fanPrivateProject344 (fun i : FanSelected346 p k =>
        markedMatrix156 (flatCore156 (seedCore156 D)) i.val) (fun i => L i.val)
  let A := LinearMap.range (graphProject154 (n:=n) (markedProject156 D L k))
  let f : A →ₗ[ℂ] LinearMap.range Q := ((fanRestrict346 (k:=k)).comp A.subtype).codRestrict
    (LinearMap.range Q) (by rintro ⟨a,z,rfl⟩; exact ⟨fanRestrict346 z, (fan_private_project_restrict346 D L z).symm⟩)
  have hf (u : A) : (f u).val = fanRestrict346 u.val := rfl
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    have hxy := congrArg Subtype.val h
    rw [hf,hf] at hxy
    apply Subtype.ext
    funext i j d
    by_cases hi : i.val < k
    · exact congrFun (congrFun (congrFun hxy ⟨i,hi⟩) d) j
    · obtain ⟨a,ha⟩ := x.property
      obtain ⟨b,hb⟩ := y.property
      rw [← ha,← hb]
      change (markedProject156 D L k i) (a i j) d = (markedProject156 D L k i) (b i j) d
      simp [markedProject156,hi]
  · rintro ⟨b,u,rfl⟩
    let W : CoreArray154 n q p := fun i j d => if hi : i.val < k then u ⟨i,hi⟩ d j else 0
    have hW : fanRestrict346 W = u := by ext i d j; exact dif_pos i.property
    refine ⟨⟨_,W,rfl⟩,Subtype.ext ?_⟩
    rw [hf,fan_private_project_restrict346,hW]

theorem fan_private_chart_value346 (D : Blocks149 n q R p)
    (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ) (k : ℕ)
    (z : LinearMap.range (graphProject154 (n:=n) (markedProject156 D L k))) :
    (fanPrivateChart346 D L k z).val = fanRestrict346 z.val := rfl

#print axioms fan_private_chart_value346
end
end RectangularH3.FortyEight.SmallWide


namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section
variable {H I O S K : Type}
variable [Fintype H] [Fintype I] [Fintype O] [Fintype K]
variable [DecidableEq I] [DecidableEq O]

/-- On the same physical witness (\omega), normalized mixed
dominance implies mixed dominance with the private bases restored. -/
theorem fan_private_restore_on_same_witness370 {Ω : Type}
    (F : FanPrivate344 H O I) (L : H → Matrix I O ℂ)
    (hL : ∀ i, L i * F i = 1)
    (J : LinearMap.range (fanPrivateProject344 F L) ≃ₗ[ℂ] (K → ℂ))
    (good : Ω → Prop) (s : Ω → S → ℂ) (z : Ω → K → ℂ)
    (hit : ∀ Q : MvPolynomial (S ⊕ K) ℂ, Q ≠ 0 →
      ∃ ω, good ω ∧ eval (Sum.elim (s ω) (z ω)) Q ≠ 0)
    (P : MvPolynomial (S ⊕ (H × O × I)) ℂ) (hP : P ≠ 0) :
    ∃ (B : H → Matrix I I ℂ) (ω : Ω), (∀ i, (B i).det ≠ 0) ∧ good ω ∧
      eval (Sum.elim (s ω) (fun b : H × O × I =>
        ((F b.1 + (J.symm (z ω)).val b.1)*B b.1) b.2.1 b.2.2)) P ≠ 0 := by
  obtain ⟨B,hB,Q,hQ,hEval⟩ := fan_private_guard_pullback344 F L hL J P hP
  obtain ⟨ω,hω,hn⟩ := hit Q hQ
  exact ⟨B,ω,hB,hω,(hEval _ _) ▸ hn⟩

#print axioms fan_private_restore_on_same_witness370
end
end RectangularH3.FortyEight.SmallWide
