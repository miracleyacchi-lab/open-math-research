import ComboMark

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {P A B : Type*} [Fintype P] [Fintype A] [Fintype B]

def mixedJoin (m : Option P → A → ℂ) (n : Option P → B → ℂ) :
    Option P → (A ⊕ B) → ℂ := fun j => Sum.elim (m j) (n j)

omit [Fintype P] in
theorem markAt_zero (m : Option P → A → ℂ) (f : A × P → ℂ) (j : Option P)
    (h : ∀ a, m j a=0) : markAt m j f=0 := by
  funext p
  simp [markAt,h]

theorem markFirst_zero (v : SharedVar P → ℂ) (j : Option P) :
    markFirst v j 0=0 := by simp [markFirst,sharedDot]

theorem markSecond_zero (v : SharedVar P → ℂ) (lam : P → ℂ) (j : Option P) :
    markSecond v lam j 0=0 := by simp [markSecond,sharedDot]

theorem markThird_zero (v : SharedVar P → ℂ) (s : Option P → ℂ) (j : Option P) :
    markThird v s j 0=0 := by simp [markThird,sharedDot]

theorem combo_split (m : Option P → A → ℂ) (n : Option P → B → ℂ)
    (sep : ∀ j, (∀ a, m j a=0) ∨ (∀ b, n j b=0))
    (s : Option P → ℂ) (lam : P → ℂ) (v : SharedVar P → ℂ)
    (hm : ComboKills m s lam v) (hn : ComboKills n s lam v) :
    ComboKills (mixedJoin m n) s lam v := by
  intro f h0 h1 h2
  let fL : A × P → ℂ := fun (a,p) => f (Sum.inl a,p)
  let fR : B × P → ℂ := fun (b,p) => f (Sum.inr b,p)
  have H (j : Option P) : markAt (mixedJoin m n) j f = markAt m j fL + markAt n j fR := by
    funext p
    simp [markAt,mixedJoin,Fintype.sum_sum_type,fL,fR]
  have left (j : Option P) (G : (P → ℂ) → ℂ) (G0 : G 0=0)
      (h : G (markAt (mixedJoin m n) j f)=0) : G (markAt m j fL)=0 := by
    rcases sep j with a | b
    · simpa only [markAt_zero m fL j a] using G0
    · simpa only [H j,markAt_zero n fR j b,add_zero] using h
  have right (j : Option P) (G : (P → ℂ) → ℂ) (G0 : G 0=0)
      (h : G (markAt (mixedJoin m n) j f)=0) : G (markAt n j fR)=0 := by
    rcases sep j with a | b
    · simpa only [H j,markAt_zero m fL j a,zero_add] using h
    · simpa only [markAt_zero n fR j b] using G0
  have hl := hm fL
    (fun j => left j _ (markFirst_zero v j) (h0 j))
    (fun j => left j _ (markSecond_zero v lam j) (h1 j))
    (fun j => left j _ (markThird_zero v s j) (h2 j))
  have hr := hn fR
    (fun j => right j _ (markFirst_zero v j) (h0 j))
    (fun j => right j _ (markSecond_zero v lam j) (h1 j))
    (fun j => right j _ (markThird_zero v s j) (h2 j))
  funext ⟨d,p⟩
  cases d with
  | inl d => exact congrFun hl (d,p)
  | inr d => exact congrFun hr (d,p)

theorem split_combo_open (m : Option P → A → ℂ) (n : Option P → B → ℂ)
    (sep : ∀ j, (∀ a, m j a=0) ∨ (∀ b, n j b=0))
    (s : Option P → ℂ) (lam : P → ℂ)
    (hm : ∃ v, ComboKills m s lam v) (hn : ∃ v, ComboKills n s lam v) :
    Contact.Generic (ComboKills (mixedJoin m n) s lam) :=
  ((combo_open m s lam hm).and (combo_open n s lam hn)).mono
    (fun v hv => combo_split m n sep s lam v hv.1 hv.2)

#print axioms split_combo_open
end
end RectangularH3.OneSided
