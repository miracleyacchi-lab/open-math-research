import PairBase39

/-! The three nonstandard interpolation systems. All are statements
about the original Split26.matrix or one explicitly adjoined column. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
variable {I J K L R S A B C U V D : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V] [Fintype D]

def Marked (I J K R A B C : Type) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    (r : R) (b : B) : Prop :=
  ∃ p : Par I J K R A B C → ℂ, At p ∧ ∀ k, z p (.inl r) k = z p (.inr (.inr b)) k

def Paired (I J K R A B C : Type) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    (r s : R) : Prop :=
  ∃ p : Par I J K R A B C → ℂ, At p ∧ ∀ k, z p (.inl r) k = z p (.inl s) k

def extraMat {F : Type} [Mul F] [Zero F]
    (p : Par I J K R A B C → F) (v : K → F) (d e : C) :
    Matrix (Row I J K) (Col I J K R A B C ⊕ Unit) F
  | row, .inl col => matrix p row col
  | (i,j,k), .inr _ => x p (.inr (.inr d)) i * y p (.inr (.inr e)) j * v k

def Extra (I J K R A B C : Type) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C]
    (d e : C) : Prop :=
  ∃ (p : Par I J K R A B C → ℂ) (v : K → ℂ),
    Function.Surjective (extraMat p v d e).mulVec

def tieY (u v : YLab R A C) : Par I J K R A B C → Par I J K R A B C
  | .inl a => .inl a
  | .inr (.inl (t,j)) => .inr (.inl (if t=u then v else t,j))
  | .inr (.inr a) => .inr (.inr a)

def tieZ (u v : ZLab R A B) : Par I J K R A B C → Par I J K R A B C
  | .inl a => .inl a
  | .inr (.inl a) => .inr (.inl a)
  | .inr (.inr (t,k)) => .inr (.inr (if t=u then v else t,k))

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C] in
theorem tiedY (p : Par I J K R A B C → ℂ) (u v : YLab R A C) (j : J) :
    y (p ∘ tieY u v) u j = y (p ∘ tieY u v) v j := by
  by_cases he : v=u <;> simp [y,tieY,he]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C] in
theorem tiedZ (p : Par I J K R A B C → ℂ) (u v : ZLab R A B) (k : K) :
    z (p ∘ tieZ u v) u k = z (p ∘ tieZ u v) v k := by
  by_cases he : v=u <;> simp [z,tieZ,he]

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C] in
theorem exactY {p : Par I J K R A B C → ℂ} {u v : YLab R A C}
    (h : ∀ j, y p u j = y p v j) : p ∘ tieY u v = p := by
  funext t
  rcases t with a | ⟨t,j⟩ | a
  · rfl
  · change p (.inr (.inl (if t=u then v else t,j))) = _
    by_cases he : t=u
    · subst t
      rw [if_pos rfl]
      exact (h j).symm
    · rw [if_neg he]
  · rfl

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C] in
theorem exactZ {p : Par I J K R A B C → ℂ} {u v : ZLab R A B}
    (h : ∀ k, z p u k = z p v k) : p ∘ tieZ u v = p := by
  funext t
  rcases t with a | a | ⟨t,k⟩
  · rfl
  · rfl
  · change p (.inr (.inr (if t=u then v else t,k))) = _
    by_cases he : t=u
    · subst t
      rw [if_pos rfl]
      exact (h k).symm
    · rw [if_neg he]

theorem by_card {a b c r x y z : ℕ} (h : NatRealized a b c r x y z)
    (hi : Fintype.card I = a) (hj : Fintype.card J = b) (hk : Fintype.card K = c)
    (hr : Fintype.card R = r) (ha : Fintype.card A = x) (hb : Fintype.card B = y)
    (hc : Fintype.card C = z) : Realized I J K R A B C :=
  realized_relabel (Fintype.equivFinOfCardEq hi) (Fintype.equivFinOfCardEq hj)
    (Fintype.equivFinOfCardEq hk) (Fintype.equivFinOfCardEq hr)
    (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq hb)
    (Fintype.equivFinOfCardEq hc) h

def direct {M N : Type} (e : M ≃ N) (i : M) (j : N) : M ≃ N :=
  e.trans (Equiv.swap (e i) j)

@[simp] theorem direct_at {M N : Type} (e : M ≃ N) (i : M) (j : N) :
    direct e i j i = j := by simp [direct]

theorem mark_move {I' J' K' R' A' B' C' : Type}
    [DecidableEq I'] [DecidableEq J'] [DecidableEq K']
    [Fintype I'] [Fintype J'] [Fintype K'] [Fintype R']
    [Fintype A'] [Fintype B'] [Fintype C']
    {r' : R'} {b' : B'} (h : Marked I' J' K' R' A' B' C' r' b')
    (i : I ≃ I') (j : J ≃ J') (k : K ≃ K') (r : R ≃ R') (a : A ≃ A')
    (b : B ≃ B') (c : C ≃ C') (r₀ : R) (b₀ : B) : Marked I J K R A B C r₀ b₀ := by
  obtain ⟨p,hp,he⟩ := h
  let d := direct r r₀ r'
  let f := direct b b₀ b'
  refine ⟨p ∘ parRelabel i j k d a f c, ?_, ?_⟩
  · refine reindex_surj (Equiv.prodCongr i (Equiv.prodCongr j k))
      (colRelabel i j k d a f c) _ _ hp ?_
    rintro ⟨u,v,w⟩ (⟨t,u'|v'|w'⟩|⟨t,u'⟩|⟨t,v'⟩|⟨t,w'⟩) <;>
      simp [matrix,x,y,z,parRelabel,colRelabel]
  · intro w
    simpa [z,parRelabel,d,f] using he (k w)

#print axioms exactY
#print axioms exactZ
#print axioms by_card
#print axioms mark_move
end
end RectangularH3.Split26.Pair39

/-! Absorb one marked owner–B-arm coincidence in a partition of the
first axis.  In cyclic coordinates the unused projected owner column is
deleted on the first side. Its free parameter can therefore be chosen
to match the projected B-arm. The owner remains free on the other side. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
variable {I J K L R S A B C U V D : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V] [Fintype D]

theorem pull_tied {σ : Type} (e : Par I J K R A B C ↪ σ)
    (f : σ → σ) (g : Par I J K R A B C → Par I J K R A B C)
    (p : Par I J K R A B C → ℂ) (h : At p) (fix : p ∘ g = p)
    (comm : f ∘ e = e ∘ g) : ∃ q : σ → ℂ, At (q ∘ f ∘ e) := by
  obtain ⟨q,hq⟩ := extend_parameter e p
  refine ⟨q,?_⟩
  rw [comm, ← Function.comp_assoc, hq, fix]
  exact h

theorem spareC (e : C ↪ D) (d : D) (a : A) (ne : ∀ c, e c ≠ d)
    (h : Realized I J K R A B C) :
    ∃ p : Par I J K R A B D → ℂ, At p ∧
      ∀ j, y p (.inr (.inl a)) j = y p (.inr (.inr d)) j := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨p,hp⟩ := extend_parameter (skipC e) q
  let f : Par I J K R A B D → Par I J K R A B D :=
    tieY (.inr (.inr d)) (.inr (.inl a))
  have he : f ∘ skipC e = skipC e := by
    funext t
    rcases t with t | ⟨r|v|c,j⟩ | t <;>
      simp [f,tieY,skipC,ne]
  refine ⟨p ∘ f,keepC e ?_,fun j => (tiedY p (.inr (.inr d)) (.inr (.inl a)) j).symm⟩
  rw [Function.comp_assoc, he, hp]
  exact hq

theorem marked_first_axis (s : S) (a : A) (e : D ↪ C ⊕ S) (ne : ∀ d, e d ≠ .inr s)
    (hl : Realized I J K R A B D) (hr : Realized I J L S U V (C ⊕ R)) :
    Marked (K ⊕ L) I J (R ⊕ S) C (A ⊕ U) (B ⊕ V) (.inr s) (.inl a) := by
  let Ω := Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C
  let f : Ω → Ω := tieY (.inr (.inl (.inl a))) (.inl (.inr s))
  have left : ∃ p : Ω → ℂ,
      At (p ∘ f ∘ (injLeft : Par I J K R A B (C ⊕ S) ↪ Ω)) := by
    obtain ⟨p,hp,he⟩ := spareC e (.inr s) a ne hl
    refine pull_tied _ _ _ p hp (exactY he) ?_
    funext t
    rcases t with t | ⟨r|a'|c|s',j⟩ | t
    · rfl
    · simp [f,tieY,injLeft,leftXY]; rfl
    · change f (.inr (.inl (.inr (.inl (.inl a')),j))) = _
      by_cases ht : a'=a <;> simp [f,tieY,ht] <;> rfl
    · simp [f,tieY,injLeft,leftXY]; rfl
    · simp [f,tieY,injLeft,leftXY]; rfl
    · rfl
  have right : ∃ p : Ω → ℂ,
      At (p ∘ f ∘ (injRight : Par I J L S U V (C ⊕ R) ↪ Ω)) := by
    obtain ⟨p,hp⟩ := hr
    refine pull_tied _ _ id p hp rfl ?_
    funext t
    rcases t with t | ⟨s'|u|c|r,j⟩ | t
    · rfl
    · simp [f,tieY,injRight,rightXY]; rfl
    · change f (.inr (.inl (.inr (.inl (.inr u)),j))) = _
      simp [f,tieY]; rfl
    · simp [f,tieY,injRight,rightXY]; rfl
    · simp [f,tieY,injRight,rightXY]; rfl
    · rfl
  obtain ⟨p,hp,hq⟩ := jointly _ _ left right
  refine ⟨(zeroInactive (p ∘ f) ∘ parBC) ∘ parAB,
    at_ab (at_bc (at_split (p ∘ f) hp hq)),?_⟩
  intro j
  exact (tiedY p (.inr (.inl (.inl a))) (.inl (.inr s)) j).symm

#print axioms spareC
#print axioms marked_first_axis
end
end RectangularH3.Split26.Pair39

/-! Put the distinguished owner and its mate's projected arm on
one side of a C-split. Then recombine two opposite B-sides: each
marked B arm becomes the other side's owner. -/
namespace RectangularH3.Split26.Pair39
noncomputable section
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
variable {I J K L R S A B C U V : Type}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [Fintype R] [Fintype S] [Fintype A] [Fintype B] [Fintype C]
variable [Fintype U] [Fintype V]

theorem marked_third_axis (r : R) (b : B)
    (hl : Marked I J K R A B (C ⊕ S) r b)
    (hr : Realized I J L S U V (C ⊕ R)) :
    Marked I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C (.inl r) (.inl b) := by
  let Ω := Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C
  let f : Ω → Ω := tieZ (.inr (.inr (.inl b))) (.inl (.inl r))
  have left : ∃ p : Ω → ℂ,
      At (p ∘ f ∘ (injLeft : Par I J K R A B (C ⊕ S) ↪ Ω)) := by
    obtain ⟨p,hp,he⟩ := hl
    refine pull_tied _ _ _ p hp (exactZ (fun k => (he k).symm)) ?_
    funext t
    rcases t with t | t | ⟨r'|a|b',k⟩
    · rfl
    · rfl
    · simp [f,tieZ,injLeft,leftZ]; rfl
    · simp [f,tieZ,injLeft,leftZ]; rfl
    · change f (.inr (.inr (.inr (.inr (.inl b')),.inl k))) = _
      by_cases ht : b'=b <;> simp [f,tieZ,ht] <;> rfl
  have right : ∃ p : Ω → ℂ,
      At (p ∘ f ∘ (injRight : Par I J L S U V (C ⊕ R) ↪ Ω)) := by
    obtain ⟨p,hp⟩ := hr
    refine pull_tied _ _ id p hp rfl ?_
    funext t
    rcases t with t | t | ⟨s|u|v,k⟩
    · rfl
    · rfl
    · simp [f,tieZ,injRight,rightZ]; rfl
    · simp [f,tieZ,injRight,rightZ]; rfl
    · change f (.inr (.inr (.inr (.inr (.inr v)),.inr k))) = _
      simp [f,tieZ]; rfl
  obtain ⟨p,hp,hq⟩ := jointly _ _ left right
  refine ⟨zeroInactive (p ∘ f),at_split (p ∘ f) hp hq,?_⟩
  rintro (k|l)
  · exact (tiedZ p (.inr (.inr (.inl b))) (.inl (.inl r)) (.inl k)).symm
  · rfl

theorem pair_second_axis (r : R) (s : S)
    (hl : Marked I K J R A (C ⊕ S) B r (.inr s))
    (hr : Marked I L J S U (C ⊕ R) V s (.inr r)) :
    Paired I (K ⊕ L) J (R ⊕ S) (A ⊕ U) C (B ⊕ V) (.inl r) (.inr s) := by
  let Ω := Par I J (K ⊕ L) (R ⊕ S) (A ⊕ U) (B ⊕ V) C
  let f : Ω → Ω := tieY (.inl (.inl r)) (.inl (.inr s))
  have left : ∃ p : Ω → ℂ,
      At (p ∘ f ∘ (injLeft : Par I J K R A B (C ⊕ S) ↪ Ω)) := by
    obtain ⟨p,hp,he⟩ := hl
    have he' : ∀ j, y (p ∘ parBC) (.inl r) j = y (p ∘ parBC) (.inr (.inr (.inr s))) j := he
    refine pull_tied _ _ _ _ (at_bc hp) (exactY he') ?_
    funext t
    rcases t with t | ⟨r'|a|c|s',j⟩ | t
    · rfl
    · change f (.inr (.inl (.inl (.inl r'),j))) = _
      by_cases ht : r'=r <;> simp [f,tieY,ht] <;> rfl
    · simp [f,tieY,injLeft,leftXY]; rfl
    · simp [f,tieY,injLeft,leftXY]; rfl
    · change f (.inr (.inl (.inl (.inr s'),j))) = _
      simp [f,tieY]; rfl
    · rfl
  have right : ∃ p : Ω → ℂ,
      At (p ∘ f ∘ (injRight : Par I J L S U V (C ⊕ R) ↪ Ω)) := by
    obtain ⟨p,hp,he⟩ := hr
    have he' : ∀ j, y (p ∘ parBC) (.inr (.inr (.inr r))) j = y (p ∘ parBC) (.inl s) j :=
      fun j => (he j).symm
    refine pull_tied _ _ _ _ (at_bc hp) (exactY he') ?_
    funext t
    rcases t with t | ⟨s'|a|c|r',j⟩ | t
    · rfl
    · change f (.inr (.inl (.inl (.inr s'),j))) = _
      simp [f,tieY]; rfl
    · simp [f,tieY,injRight,rightXY]; rfl
    · simp [f,tieY,injRight,rightXY]; rfl
    · change f (.inr (.inl (.inl (.inl r'),j))) = _
      by_cases ht : r'=r <;> simp [f,tieY,ht] <;> rfl
    · rfl
  obtain ⟨p,hp,hq⟩ := jointly _ _ left right
  refine ⟨zeroInactive (p ∘ f) ∘ parBC,at_bc (at_split (p ∘ f) hp hq),?_⟩
  intro j
  exact tiedY p (.inl (.inl r)) (.inl (.inr s)) j

#print axioms marked_third_axis
#print axioms pair_second_axis
end
end RectangularH3.Split26.Pair39
