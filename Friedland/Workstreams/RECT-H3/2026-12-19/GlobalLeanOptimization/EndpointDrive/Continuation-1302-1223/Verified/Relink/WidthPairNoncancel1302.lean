import WidthOmegaVariation1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial

/-- The actual §5.7 single-pair correction: nonzero slope gaps, kernel
coefficient gamma_q, and low functional value on the secured old edge
give a nonzero first-order coefficient on the same varied raw. The
low annihilator and unchanged C-bank expansion are preserved. -/
theorem secured_pair_non_cancel1302 {E A B C P : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype P]
    (inc : A→E→Prop) [DecidableRel inc] (s : A→ℂ)
    (v : WidthRaw E A B C→ℂ) (q i l j : A) (hqi : q≠i)
    (ω L : B→ℂ) (γ : A→ℂ)
    (e : E) (f : P→E) (c u : Unit⊕P→ℂ)
    (hU : ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec u=ω)
    (hC : ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval v)).mulVec c=
      (foreignB1302 inc s v i).mulVec γ)
    (hu : u (.inl ())=1)
    (hL : ∑ b,L b*ω b=0)
    (hsqi : s q-s i≠0) (hsji : s j-s i≠0) (hsjl : s j-s l≠0)
    (hγ : γ q≠0) (he : ∑ b,L b*v (.inl (e,b))≠0)
    (Cterm : ℂ) :
    ∃ t : ℂ,
      let w := varyU1302 v q ω t
      let c' := c+(t*(s q-s i)*γ q)•u
      ((oldYPoly1302 (Sum.elim (fun _ : Unit=>e) f)).map (eval w)).mulVec c' =
        (foreignB1302 inc s w i).mulVec γ ∧
      (∀ j', (∑ b,L b*foreignB1302 inc s w l b j') =
        ∑ b,L b*foreignB1302 inc s v l b j') ∧
      foreignC1302 inc s w i=foreignC1302 inc s v i ∧
      foreignC1302 inc s w l=foreignC1302 inc s v l ∧
      ((s j-s l)/(s j-s i))*c' (.inl ())*(∑ b,L b*w (.inl (e,b)))+Cterm≠0 := by
  let p := (s j-s l)/(s j-s i)
  let h := ∑ b,L b*v (.inl (e,b))
  let α := p*c (.inl ())*h+Cterm
  let β := p*((s q-s i)*γ q)*h
  have hp : p≠0 := div_ne_zero hsjl hsji
  have hβ : β≠0 := mul_ne_zero (mul_ne_zero hp (mul_ne_zero hsqi hγ)) he
  let t : ℂ := if α=0 then 1 else 0
  have hNon : α+t*β≠0 := by
    by_cases hh : α=0
    · simp [t,hh,hβ]
    · simp [t,hh]
  have hExp := high_bank_expansion_vary1302 inc s v q i hqi ω t γ e f c u hU hC hu
  refine ⟨t,hExp.1,fun j'=>low_foreignB_vary1302 inc s v q l j' ω L t hL,
    foreignC_vary_invariant1302 inc s v q ω t i,
    foreignC_vary_invariant1302 inc s v q ω t l,?_⟩
  have hold : (∑ b,L b*(varyU1302 v q ω t) (.inl (e,b)))=h := rfl
  change p*((c+(t*(s q-s i)*γ q)•u) (.inl ()))*(∑ b,L b*varyU1302 v q ω t (.inl (e,b)))+Cterm≠0
  rw [hExp.2,hold]
  convert hNon using 1
  dsimp [α,β]
  ring

#print axioms secured_pair_non_cancel1302
end RectangularH3.WidthStep
