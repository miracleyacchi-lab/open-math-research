import CentralIntervalChecker2320

namespace RectangularH3.V21Windows

/-- Exact clipped visit coordinates of V24 X.4. Nat subtraction precedes
the max with B only as a nonnegative representation of T-a+8. -/
def x4Clip0113 (a : ℕ) (R : Rect) : Rect :=
  ⟨max R.b₀ (R.t₀+8-a), R.b₁, R.t₀, min R.t₁ (R.b₁+a-8)⟩

theorem x4_clip_iff0113 (a : ℕ) (R : Rect) (b t : ℕ) :
    OnRect a (x4Clip0113 a R) b t ↔ OnRect a R b t := by
  constructor
  · intro h
    have hB := h.1
    have hU := h.2.2.2.1
    change max R.b₀ (R.t₀+8-a)≤b at hB
    change t≤min R.t₁ (R.b₁+a-8) at hU
    exact ⟨by omega,h.2.1,h.2.2.1,by omega,h.2.2.2.2⟩
  · rintro ⟨hB,hH,hT,hU,hdiag⟩
    exact ⟨max_le hB (by omega), hH, hT, le_min hU (by omega),hdiag⟩

/-- Both child boundaries are computed, not supplied by a certificate.
Ties split the first (b) edge, just as the paper. -/
def x4Children0113 (R : Rect) : Rect × Rect :=
  if R.t₁-R.t₀≤R.b₁-R.b₀ then
    (R.left ((R.b₀+R.b₁)/2), R.right ((R.b₀+R.b₁)/2))
  else (R.down ((R.t₀+R.t₁)/2), R.up ((R.t₀+R.t₁)/2))

theorem x4_children_cover0113 (a : ℕ) (R : Rect) (b t : ℕ) (h : OnRect a R b t) :
    (OnRect a (x4Children0113 R).1 b t ∧ ¬ OnRect a (x4Children0113 R).2 b t) ∨
    (OnRect a (x4Children0113 R).2 b t ∧ ¬ OnRect a (x4Children0113 R).1 b t) := by
  rcases h with ⟨hB,hH,hT,hU,hdiag⟩
  unfold x4Children0113
  split
  · let m := (R.b₀+R.b₁)/2
    by_cases hm : b≤m
    · exact .inl ⟨⟨hB,le_min hH hm,hT,hU,hdiag⟩,fun hx => by
        have hh := hx.1
        change max R.b₀ (m+1)≤b at hh
        omega⟩
    · exact .inr ⟨⟨max_le hB (by omega),hH,hT,hU,hdiag⟩,fun hx => by
        have hh := hx.2.1
        change b≤min R.b₁ m at hh
        omega⟩
  · let m := (R.t₀+R.t₁)/2
    by_cases hm : t≤m
    · exact .inl ⟨⟨hB,hH,hT,le_min hU hm,hdiag⟩,fun hx => by
        have hh := hx.2.2.1
        change max R.t₀ (m+1)≤t at hh
        omega⟩
    · exact .inr ⟨⟨hB,hH,max_le hT (by omega),hU,hdiag⟩,fun hx => by
        have hh := hx.2.2.2.1
        change t≤min R.t₁ m at hh
        omega⟩

inductive X4Cert0113 where
  | empty
  | leaf
  | split (lo hi : X4Cert0113)

def x4Check0113 (test : ℕ → Rect → Bool) (a : ℕ) (R : Rect) : X4Cert0113 → Bool
  | .empty => (x4Clip0113 a R).isEmpty a
  | .leaf => test a (x4Clip0113 a R)
  | .split lo hi =>
      let p := x4Children0113 (x4Clip0113 a R)
      x4Check0113 test a p.1 lo && x4Check0113 test a p.2 hi

theorem x4_checked_cover0113 (test : ℕ → Rect → Bool)
    (a : ℕ) (R : Rect) (tree : X4Cert0113) (ht : x4Check0113 test a R tree=true) :
    ∀ b t, OnRect a R b t → ∃ Q, OnRect a Q b t ∧ test a Q=true := by
  induction tree generalizing R with
  | empty =>
      intro b t h
      have hc := (x4_clip_iff0113 a R b t).mpr h
      simp only [x4Check0113,Rect.isEmpty,decide_eq_true_eq] at ht
      rcases hc with ⟨hB,hH,hT,hU,hdiag⟩
      omega
  | leaf =>
      exact fun b t h => ⟨x4Clip0113 a R,(x4_clip_iff0113 a R b t).mpr h,ht⟩
  | split lo hi ihlo ihhi =>
      intro b t h
      have hc := (x4_clip_iff0113 a R b t).mpr h
      rcases x4_children_cover0113 a (x4Clip0113 a R) b t hc with hc|hc
      · exact ihlo _ (Bool.and_eq_true_iff.mp ht).1 b t hc.1
      · exact ihhi _ (Bool.and_eq_true_iff.mp ht).2 b t hc.1

#print axioms x4_clip_iff0113
#print axioms x4_children_cover0113
#print axioms x4_checked_cover0113
end RectangularH3.V21Windows
