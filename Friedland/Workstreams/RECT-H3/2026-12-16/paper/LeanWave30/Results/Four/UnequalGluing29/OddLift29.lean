import BilBoth28

/-! Separate the lengths of the two lists. Opposite slopes only enter
the radial presentation; they may be prescribed arbitrarily once they
are distinct, even if their number differs from the receiving count. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
noncomputable section
open scoped BigOperators
variable {k l m n J : ℕ} {P : Type*} [Fintype P]

def Dual (t : Fin m → ℂ) (T : Fin n → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ)
    (y : Fin m → P → ℂ) (Y : Fin n → P → ℂ) : Prop :=
  ∀ (f g : Fin l → P → ℂ) (A : Fin m → P → ℂ),
    (∀ r i, read (Y i) (f r)+T i*read (Y i) (g r)=0) →
    (∀ i, sample (z i) (y i) f=0) →
    (∀ i, sample (z i) (y i) g=0) →
    (∀ i j, diff u (t j) (t i) * sample (z i) (y j) f = read (y j) (A i)) →
    f=0 ∧ g=0 ∧ A=0

variable (t : Fin m → ℂ) (T : Fin n → ℂ) (z : Fin m → Fin l → ℂ)
    (y : Fin m → P → ℂ) (w : Fin J → Fin m → ℂ) (u : ℕ)
theorem opposite (s : ℕ) (hb : Fintype.card P=k+1+s) (hn : n=k+2+2*s)
    (hi : Function.Injective T) (Q : Projection P k) (hs : Separate t z y w u Q) :
    ∃ (Q' : Projection P k) (Y : Fin n → P → ℂ),
      Separate t z y w u Q' ∧ Presents T Q' Y := by
  let e : Middle k s ≃ P := Fintype.equivOfCardEq (by simp [Middle,hb])
  let d : Labels k s ≃ Fin n := Fintype.equivOfCardEq (by simp [Labels,hn])
  obtain ⟨q,h,hl,hp⟩ :=
    ((separated_open t z y w u Q hs).and ((locked_open T e d hi).and (pivot_open e))).nonempty
  exact ⟨project q,_,h,realize T _ q _ hl hp⟩

theorem dual_lift (Y : Fin n → P → ℂ) (Q : Projection P k)
    (hy : Submodule.span ℂ (Set.range y)=⊤) (hw : ∀ j, ∑ i, w j i • y i = 0)
    (hs : Separate t z y w u Q) (hp : Presents T Q Y) : Dual t T z u y Y := by
  intro f g A h hf hg ha
  choose V h₀ h₁ using fun r => (hp (f r) (g r)).mp (h r)
  have hF := funext h₀
  subst f
  have hG := funext h₁
  subst g
  let v : Cell k l → ℂ := fun x => V x.2 x.1
  have hz : v=0 := by
    apply hs
    · intro a i
      rw [←sample_combine]
      fin_cases a
      · exact hf i
      · exact hg i
    · intro j i
      rw [←sample_merge]
      refine Eq.trans ?_ (relation_sample (w j) y (hw j) (A i))
      exact Finset.sum_congr rfl fun h _ => by rw [mul_assoc,←ha i h]
  have hz' (r : Fin l) (j : Fin k) : V r j=0 := congrFun hz (j,r)
  have clear (a : Fin 2) : (fun r => combine (Q a) (V r))=0 := by
    funext r p
    simp [combine,hz']
  refine ⟨clear 0,clear 1,?_⟩
  funext i
  apply read_span y hy
  intro j
  rw [←ha,clear]
  simp [sample,read]

theorem separates (Y : Fin n → P → ℂ) (h : Dual t T z u y Y) (hm : 0<m)
    (f : P → ℂ) (hf : ∀ i, read (y i) f=0) : f=0 := by
  have hz := (h 0 0 (fun _ => f) (by simp [read]) (by simp [sample,read])
    (by simp [sample,read]) (by intro i j; rw [hf]; simp [sample,read])).2.2
  exact congrFun hz ⟨0,hm⟩

#print axioms opposite
#print axioms dual_lift
#print axioms separates
end
end RectangularH3.Four.Bins.Shape.Opposite.Asym
