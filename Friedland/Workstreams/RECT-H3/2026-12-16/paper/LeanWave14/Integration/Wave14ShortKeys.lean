import ShortSeedDispatch

namespace RectangularH3.SubmissionWave14
open scoped Nat in
theorem short_seed_rank_cap {a u e t : ℕ} (ha : 4≤a)
    (he : e=a ∨ e=a+1) (ht : t≤expected a e (e+u)) : t≤a*(a+1) := by
  have hd : 0<a+e+(e+u)-2 := by omega
  have hD : e+u≤a+e+(e+u)-2 := by omega
  have h : expected a e (e+u)≤a*e := by
    unfold expected
    apply (ceilDiv_le_iff_le_mul hd).mpr
    simpa only [Nat.mul_comm (a*e) (a+e+(e+u)-2)] using (Nat.mul_le_mul_left (a*e) hD)
  exact ht.trans (h.trans (Nat.mul_le_mul_left _ (by omega)))

abbrev ShortKey (a : ℕ) := Fin (a-3) × Fin 2 × Fin (a*(a+1)+1)

def KeyObligation (a : ℕ) (p : ShortKey a) : Prop :=
  let u := p.1.val+1
  let e := a+p.2.1.val
  let t := p.2.2.val
  t≤expected a e (e+u) →
  0 < ShortPlateau.slope a e u t →
  let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
    (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
  expected a (e+2*j) (e+2*j+u)=t+a*j →
    ComplexSpan a (e+2*j) (e+2*j+u) (expected a (e+2*j) (e+2*j+u))

theorem short_seeds_iff_finite_keys :
    SubmissionWave10.ShortSeedsAbove 7 ↔ ∀ a, 7<a → ∀ p : ShortKey a, KeyObligation a p := by
  constructor
  · intro h a ha p
    rcases p with ⟨u,i,t⟩
    have hu := u.isLt
    have hi := i.isLt
    exact h a (u.val+1) ha (by omega) (by omega) (by omega)
      (a+i.val) t.val (by omega)
  · intro h a u ha h4 hu hgap e t he ht hs
    let p : ShortKey a := ⟨⟨u-1,by omega⟩,⟨e-a,by omega⟩,
      ⟨t,Nat.lt_succ_of_le (short_seed_rank_cap h4 he ht)⟩⟩
    have hp := h a ha p
    change KeyObligation a p at hp
    dsimp only [KeyObligation,p] at hp
    rw [show u-1+1=u by omega,show a+(e-a)=e by omega] at hp
    exact hp ht hs

theorem short_key_count (a : ℕ) :
    Fintype.card (ShortKey a) = (a-3)*(2*(a*(a+1)+1)) := by
  simp [ShortKey,Fintype.card_prod]

#print axioms short_seeds_iff_finite_keys
#print axioms short_key_count
#print axioms short_seed_rank_cap
end RectangularH3.SubmissionWave14
