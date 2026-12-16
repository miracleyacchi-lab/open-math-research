import KitPencils57

/-! Stage one: open the H amplitudes while preserving both the
coupled A,B criterion and the independent moving H criterion. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
open scoped BigOperators
variable {m n h c b l : ℕ}
variable (q : Scheme m n h) (ρ : Sender q.S q.T l) (p : Coeff q l)
    (y : Trip m n h b) (Z : Trip m n h c)

abbrev Near (q : Scheme m n h) (b c : ℕ) := DataA q b c × DataB q b c
abbrev NearPay (q : Scheme m n h) (b c : ℕ) := PayA q b c × PayB q b c

def coupled (e δ v : ℂ) : Near q b c →ₗ[ℂ] NearPay q b c :=
  let i := LinearMap.fst ℂ (DataA q b c) (DataB q b c)
  let j := LinearMap.snd ℂ (DataA q b c) (DataB q b c)
  ((aBill q ρ p y Z v).comp i + e • (xAB q y Z).comp j).prod
    ((bBill q ρ p y Z (e*δ) v).comp j + δ • (xBA q y Z).comp i)

def Closed (e δ : ℂ) := ∀ u,coupled q ρ p y Z e δ 0 u=0 → u=0
def Tall (e : ℂ) := ∀ u,hBill q p y Z e u=0 → u=0

theorem start (hA : LowA q ρ p y Z 0) (hB : LowB q ρ p y Z 0 0) :
    Closed q ρ p y Z 0 0 := by
  intro x hx
  have ha : aBill q ρ p y Z 0 x.1=0 := by simpa [coupled] using congrArg Prod.fst hx
  have hb : bBill q ρ p y Z 0 0 x.2=0 := by simpa [coupled] using congrArg Prod.snd hx
  exact Prod.ext ((lawMap_eq _ _ _ _ _ _ _ _ _ _).mp hA _ ha)
    ((lawMap_eq _ _ _ _ _ _ _ _ _ _).mp hB _ hb)

theorem away : Contact.Generic (fun x : Unit → ℂ => x ()≠0) := by
  refine ⟨MvPolynomial.X (),MvPolynomial.X_ne_zero _,?_⟩
  intro v hv
  simpa using hv

theorem above (δ : ℂ) (H : Tall q p y Z δ) :
    Contact.Generic (fun x : Unit → ℂ => Tall q p y Z (x ()*δ)) := by
  apply Jet.along_any (hBill q p y Z 0) (hBill q p y Z δ) (fun u => hBill q p y Z (u*δ)) 1
  · simpa [Tall] using H
  exact fun e => h_change q p y Z e δ

theorem first_open (hA : LowA q ρ p y Z 0) (hB : LowB q ρ p y Z 0 0)
    (hH : High q p y Z 1) :
    ∃ e δ : ℂ,e≠0 ∧ δ≠0 ∧ Closed q ρ p y Z e δ ∧ Tall q p y Z (e*δ) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun d : ℕ => (d : ℂ)) Nat.cast_injective
  have h₀ : Contact.Generic (fun x : Unit → ℂ => Closed q ρ p y Z 0 (x ())) := by
    apply Jet.along_any (coupled q ρ p y Z 0 0 0) (coupled q ρ p y Z 0 1 0)
      (fun z => coupled q ρ p y Z 0 z 0) 0
    · intro v hv
      rw [zero_smul,add_zero] at hv
      exact start q ρ p y Z hA hB v hv
    intro z v
    apply Prod.ext <;> simp [coupled]
  have hh := above q p y Z 1 ((lawMap_eq _ _ _ _ _ _ _ _ _ _).mp hH)
  obtain ⟨d,hd,hc,hH'⟩ := (away.and (h₀.and hh)).nonempty
  let δ := d ()
  have hh' := above q p y Z δ (by simpa [δ] using hH')
  have h₁ : Contact.Generic (fun x : Unit → ℂ => Closed q ρ p y Z (x ()) δ) := by
    apply Jet.along_any (coupled q ρ p y Z 0 δ 0) (coupled q ρ p y Z 1 δ 0)
      (fun z => coupled q ρ p y Z z δ 0) 0
    · intro v hv
      rw [zero_smul,add_zero] at hv
      exact hc v hv
    intro z v
    apply Prod.ext
    · simp [coupled]
    simp [coupled,b_change q ρ p y Z z δ,add_sub_add_right_eq_sub]
    abel
  obtain ⟨a,ha,hx,hy⟩ := (away.and (h₁.and hh')).nonempty
  exact ⟨a (),δ,ha,hd,hx,hy⟩

#print axioms away
#print axioms start
#print axioms above
#print axioms first_open
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57


/-! Stage two: unfreeze the second donor in the full three-receiver
system. Distinct free variables f and γ are essential here: they
avoid any assumption about the rank of a simultaneous quadratic tilt. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
noncomputable section
variable {m n h c b l : ℕ}
variable (q : Scheme m n h) (ρ : Sender q.S q.T l) (p : Coeff q l)
    (y : Trip m n h b) (Z : Trip m n h c) (e δ : ℂ)

def circuit (f γ : ℂ) : Near q b c × DataH m n b c →ₗ[ℂ] NearPay q b c × PayH m n h b c :=
  let i := LinearMap.fst ℂ (Near q b c) (DataH m n b c)
  let j := LinearMap.snd ℂ (Near q b c) (DataH m n b c)
  let a := (LinearMap.fst ℂ (DataA q b c) (DataB q b c)).comp i
  let k : DataH m n b c →ₗ[ℂ] NearPay q b c := (xAH q y Z).prod 0
  ((coupled q ρ p y Z e δ (f*γ)).comp i + γ • k.comp j).prod
    ((hBill q p y Z (e*δ)).comp j + f • (xHA q y Z).comp a)

def Ready (f γ : ℂ) := ∀ v,circuit q ρ p y Z e δ f γ v=0 → v=0

theorem wake (hC : Closed q ρ p y Z e δ) (hH : Tall q p y Z (e*δ)) :
    Ready q ρ p y Z e δ 0 0 := by
  intro v hv
  have hc : coupled q ρ p y Z e δ 0 v.1=0 := by simpa [circuit] using congrArg Prod.fst hv
  have hh : hBill q p y Z (e*δ) v.2=0 := by simpa [circuit] using congrArg Prod.snd hv
  exact Prod.ext (hC _ hc) (hH _ hh)

theorem closure_change (f γ : ℂ) (v : Near q b c) :
    coupled q ρ p y Z e δ (f*γ) v=coupled q ρ p y Z e δ 0 v+
      f • ((coupled q ρ p y Z e δ γ-coupled q ρ p y Z e δ 0) v) := by
  apply Prod.ext
  · simp [coupled,a_change q ρ p y Z f γ,add_sub_add_right_eq_sub]
    abel
  simp [coupled,owner_change q ρ p y Z (e*δ) f γ,add_sub_add_right_eq_sub]
  abel

theorem second_open (hC : Closed q ρ p y Z e δ) (hH : Tall q p y Z (e*δ)) :
    ∃ f γ : ℂ,f≠0 ∧ γ≠0 ∧ Ready q ρ p y Z e δ f γ := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun d : ℕ => (d : ℂ)) Nat.cast_injective
  have h₀ : Contact.Generic (fun x : Unit → ℂ => Ready q ρ p y Z e δ 0 (x ())) := by
    apply Jet.along_any (circuit q ρ p y Z e δ 0 0) (circuit q ρ p y Z e δ 0 1)
      (fun z => circuit q ρ p y Z e δ 0 z) 0
    · intro v hv
      rw [zero_smul,add_zero] at hv
      exact wake q ρ p y Z e δ hC hH v hv
    intro z v
    apply Prod.ext <;> simp [circuit]
  obtain ⟨d,hd,hc⟩ := (away.and h₀).nonempty
  let γ := d ()
  have h₁ : Contact.Generic (fun x : Unit → ℂ => Ready q ρ p y Z e δ (x ()) γ) := by
    apply Jet.along_any (circuit q ρ p y Z e δ 0 γ) (circuit q ρ p y Z e δ 1 γ)
      (fun z => circuit q ρ p y Z e δ z γ) 0
    · intro v hv
      rw [zero_smul,add_zero] at hv
      exact hc v hv
    intro z v
    apply Prod.ext
    · simp [circuit,closure_change q ρ p y Z e δ z γ,add_sub_add_right_eq_sub]
      abel
    simp [circuit]
  obtain ⟨a,ha,hx⟩ := (away.and h₁).nonempty
  exact ⟨a (),γ,ha,hd,hx⟩

theorem live (hA : LowA q ρ p y Z 0) (hB : LowB q ρ p y Z 0 0) (hH : High q p y Z 1) :
    ∃ e δ f γ : ℂ,e≠0 ∧ δ≠0 ∧ f≠0 ∧ γ≠0 ∧ Ready q ρ p y Z e δ f γ := by
  obtain ⟨e,δ,he,hδ,hc,hh⟩ := first_open q ρ p y Z hA hB hH
  obtain ⟨f,γ,hf,hγ,hr⟩ := second_open q ρ p y Z e δ hc hh
  exact ⟨e,δ,f,γ,he,hδ,hf,hγ,hr⟩

#print axioms wake
#print axioms closure_change
#print axioms second_open
#print axioms live
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57
