import ResearchVerification.Friedland.GenericSquareGrowth

/-! Common-core/head decomposition for the retained small odd square
certificates. The tests are literal restrictions of the actual tangent
arms on a single shared factor tuple. Local and cross injectivity are
explicit hypotheses; this file does not assert the finite certificates. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreSupport

open GroupedCollisionGlue
open scoped BigOperators

section General

variable {K I B R H : Type*} [Field K] [Fintype I] [Fintype B]

def inside (block : B → Option H) (b : Option H) (j : B) : Prop :=
  block j = none ∨ block j = b

def covered (block : B → Option H) (j k : B) : Prop :=
  block j = none ∨ block k = none ∨ block j = block k

def crossRegion (block : B → Option H) (b c : H) (j k : B) : Prop :=
  block j = some b ∧ block k = some c

noncomputable def cut (P : B → B → Prop) (F : I × B × B → K) :
    I × B × B → K := by
  classical
  exact fun q => if P q.2.1 q.2.2 then F q else 0

noncomputable def restrict (P : B → Prop) (v : B → K) : B → K := by
  classical
  exact fun j => if P j then v j else 0

def Supported (block : B → Option H) (owner : R → Option H)
    (V : R → B → K) : Prop :=
  ∀ t j, ¬ inside block (owner t) j → V t j = 0

/-- One actual local test contains all three pure-point arms in its
head/core support, and the mixed-point arms restricted to that same
support. At b=none it contains the common core itself. -/
def LocalTest (_block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K) (b : Option H)
    (G : I × B × B → K) : Prop :=
  ∀ t, owner t=b ∨ owner t=none →
    (∀ u : I → K, eval3 G u (Y t) (Z t)=0) ∧
    (∀ v : B → K, eval3 G (X t) v (Z t)=0) ∧
    (∀ w : B → K, eval3 G (X t) (Y t) w=0)

def CrossTest (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K) (b c : H)
    (G : I × B × B → K) : Prop :=
  (∀ t, owner t=some c → ∀ v : B → K, eval3 G (X t) v (Z t)=0) ∧
  (∀ t, owner t=some b → ∀ w : B → K, eval3 G (X t) (Y t) w=0)

omit [Fintype B] in
theorem supported_local (block : B → Option H) (owner : R → Option H)
    (V : R → B → K) (hv : Supported block owner V)
    (t : R) (b : Option H) (ht : owner t=b ∨ owner t=none)
    (j : B) (hj : ¬ inside block b j) : V t j=0 := by
  apply hv t j
  rcases ht with ht|ht
  · simpa only [ht] using hj
  · intro hi
    apply hj
    rw [ht] at hi
    exact Or.inl (hi.elim id id)

theorem local_of_conormal (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (F : I × B × B → K) (hF : Conormal X Y Z F)
    (b : Option H) :
    LocalTest block owner X Y Z b
      (cut (fun j k => inside block b j ∧ inside block b k) F) := by
  classical
  intro t ht
  have hY := supported_local block owner Y hy t b ht
  have hZ := supported_local block owner Z hz t b ht
  refine ⟨?_,?_,?_⟩
  · intro u
    calc
      _ = eval3 F u (Y t) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,hj,hk]
        · simp [cut,hj,hk,hZ _ hk]
        · simp [cut,hj,hk,hY _ hj]
        · simp [cut,hj,hk,hY _ hj]
      _ = 0 := hF.1 t u
  · intro v
    calc
      _ = eval3 F (X t) (restrict (inside block b) v) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk,hZ _ hk]
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk]
      _ = 0 := hF.2.1 t _
  · intro w
    calc
      _ = eval3 F (X t) (Y t) (restrict (inside block b) w) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : inside block b q.2.1 <;>
          by_cases hk : inside block b q.2.2
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk]
        · simp [cut,restrict,hj,hk,hY _ hj]
        · simp [cut,restrict,hj,hk]
      _ = 0 := hF.2.2 t _

/-- Once the common core and every head/core region vanish, the two
remaining long-arm equations on an ordered cross sector are literal
original equations with all other terms zero. -/
theorem cross_of_conormal (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (F : I × B × B → K) (hF : Conormal X Y Z F)
    (h0 : ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (b c : H) : CrossTest owner X Y Z b c (cut (crossRegion block b c) F) := by
  classical
  constructor
  · intro t ht v
    calc
      _ = eval3 F (X t) (restrict (fun j => block j=some b) v) (Z t) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hj : block q.2.1=some b
        · by_cases hk : block q.2.2=some c
          · simp [cut,crossRegion,restrict,hj,hk]
          · by_cases hc : block q.2.2=none
            · have hq := h0 q (Or.inr (Or.inl hc))
              simp [cut,crossRegion,restrict,hj,hk,hq]
            · have hq := hz t q.2.2 (by simp [inside,ht,hc,hk])
              simp [cut,crossRegion,restrict,hj,hk,hq]
        · simp [cut,crossRegion,restrict,hj]
      _ = 0 := hF.2.1 t _
  · intro t ht w
    calc
      _ = eval3 F (X t) (Y t) (restrict (fun k => block k=some c) w) := by
        unfold eval3
        apply Finset.sum_congr rfl
        intro q _
        by_cases hk : block q.2.2=some c
        · by_cases hj : block q.2.1=some b
          · simp [cut,crossRegion,restrict,hj,hk]
          · by_cases hc : block q.2.1=none
            · have hq := h0 q (Or.inl hc)
              simp [cut,crossRegion,restrict,hj,hk,hq]
            · have hq := hy t q.2.1 (by simp [inside,ht,hc,hj])
              simp [cut,crossRegion,restrict,hj,hk,hq]
        · simp [cut,crossRegion,restrict,hk]
      _ = 0 := hF.2.2 t _

/-- The local hypothesis is joint over all heads, not a separate
choice of common-core variables for each head. -/
theorem conormal_zero (block : B → Option H) (owner : R → Option H)
    (X : R → I → K) (Y Z : R → B → K)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (hlocal : ∀ F : I × B × B → K,
      (∀ b : Option H, LocalTest block owner X Y Z b
        (cut (fun j k => inside block b j ∧ inside block b k) F)) →
      ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (hcross : ∀ b c : H, b≠c → ∀ F : I × B × B → K,
      (∀ q : I × B × B, ¬ crossRegion block b c q.2.1 q.2.2 → F q=0) →
      CrossTest owner X Y Z b c F → F=0)
    (F : I × B × B → K) (hF : Conormal X Y Z F) : F=0 := by
  classical
  have h0 := hlocal F (local_of_conormal block owner X Y Z hy hz F hF)
  funext q
  by_cases hc : covered block q.2.1 q.2.2
  · exact h0 q hc
  · cases hj : block q.2.1 with
    | none => exact False.elim (hc (Or.inl hj))
    | some b =>
      cases hk : block q.2.2 with
      | none => exact False.elim (hc (Or.inr (Or.inl hk)))
      | some c =>
        have hbc : b≠c := by
          intro he
          subst c
          exact hc (Or.inr (Or.inr (hj.trans hk.symm)))
        have hG := hcross b c hbc (cut (crossRegion block b c) F)
          (by intro v hv; simp [cut,hv])
          (cross_of_conormal block owner X Y Z hy hz F hF h0 b c)
        simpa [cut,crossRegion,hj,hk] using congrFun hG q

end General

-- GenericSquareGrowth.Spans uses Type (universe zero). Preserve the
-- universe-polymorphic local/conormal lemmas above.
variable {I B R : Type} {H : Type*} [Fintype I] [Fintype B]
variable [Fintype R] [DecidableEq I] [DecidableEq B]

theorem spans (block : B → Option H) (owner : R → Option H)
    (X : R → I → ℂ) (Y Z : R → B → ℂ)
    (hy : Supported block owner Y) (hz : Supported block owner Z)
    (hlocal : ∀ F : I × B × B → ℂ,
      (∀ b : Option H, LocalTest block owner X Y Z b
        (cut (fun j k => inside block b j ∧ inside block b k) F)) →
      ∀ q : I × B × B, covered block q.2.1 q.2.2 → F q=0)
    (hcross : ∀ b c : H, b≠c → ∀ F : I × B × B → ℂ,
      (∀ q : I × B × B, ¬ crossRegion block b c q.2.1 q.2.2 → F q=0) →
      CrossTest owner X Y Z b c F → F=0) :
    GenericSquareGrowth.Spans I B R := by
  exact ⟨X,Y,Z,spans_of_conormal_zero X Y Z
    (conormal_zero block owner X Y Z hy hz hlocal hcross)⟩

#print axioms local_of_conormal
#print axioms cross_of_conormal
#print axioms conormal_zero
#print axioms spans

end ResearchVerification.Friedland.SquareH2.HeadCoreSupport
