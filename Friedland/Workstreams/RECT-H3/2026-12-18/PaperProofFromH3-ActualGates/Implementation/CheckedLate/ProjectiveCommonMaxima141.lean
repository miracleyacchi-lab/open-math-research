import ProjectiveRankOpenTests141
import Mathlib.Order.Lattice.Nat

/-! Select the actual support and every actual marker maximum on one
maximal-Jacobian conormal, together with any finitely many separately
witnessed polynomially open tests. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section

private theorem attain_bounded_nat141 {X : Type*} (D : X → Prop) (f : X → ℕ)
    (b : X) (hb : D b) (n : ℕ) (h : ∀ x, D x → f x≤n) :
    ∃ a, D a ∧ ∀ x, D x → f x≤f a := by
  let S : Set ℕ := {l | ∃ x, D x ∧ f x=l}
  have ne : S.Nonempty := ⟨f b,b,hb,rfl⟩
  have bd : BddAbove S := ⟨n,by
    rintro l ⟨x,hx,rfl⟩
    exact h x hx⟩
  obtain ⟨a,ha,haS⟩ := Nat.sSup_mem ne bd
  refine ⟨a,ha,fun x hx => ?_⟩
  rw [haS]
  exact le_csSup bd ⟨x,hx,rfl⟩

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [Fintype I] in
theorem exists_max_actual_rank141 :
    ∃ d : ℕ, ∃ base : MarkedState141 K I A B C, base.good d ∧
      ∀ s : MarkedState141 K I A B C, s.jac.rank≤d := by
  classical
  let b : MarkedState141 K I A B C := ⟨0,0,0,0⟩
  obtain ⟨a,_,h⟩ := attain_bounded_nat141 (X:=MarkedState141 K I A B C)
    (fun _ => True) (fun s => s.jac.rank) b True.intro _ (fun s _ => rank_le_card_width s.jac)
  exact ⟨a.jac.rank,{a with f:=0},⟨rfl,by simp⟩,fun s => h s True.intro⟩

theorem actual_support_marker_simultaneous_maxima141
    (P : MarkedState141 K I A B C → Prop) (hP : PolyOpenTest141 P)
    (d : ℕ) (hG : ∀ s : MarkedState141 K I A B C, s.jac.rank≤d)
    (b : MarkedState141 K I A B C) (hb : b.good d) (hPb : P b) :
    ∃ a : MarkedState141 K I A B C, a.good d ∧ P a ∧
      (∀ s : MarkedState141 K I A B C, s.good d →
        (conormalMatrix139 s.f).rank ≤ (conormalMatrix139 a.f).rank) ∧
      ∀ i : I, ∀ s : MarkedState141 K I A B C, s.good d →
        (markerTest140 (s.x i) (s.y i)*conormalMatrix139 s.f).rank ≤
        (markerTest140 (a.x i) (a.y i)*conormalMatrix139 a.f).rank := by
  classical
  let S := MarkedState141 K I A B C
  let supRank (s : S) := (conormalMatrix139 s.f).rank
  let markerRank (i : I) (s : S) :=
    (markerTest140 (s.x i) (s.y i)*conormalMatrix139 s.f).rank
  obtain ⟨u,hu,hs⟩ := attain_bounded_nat141 (fun s : S => s.good d) supRank b hb _
    (fun s _ => rank_le_card_width _)
  have hmark (i : I) : ∃ v : S, v.good d ∧ ∀ s : S, s.good d → markerRank i s≤markerRank i v :=
    attain_bounded_nat141 (fun s : S => s.good d) (markerRank i) b hb _
      (fun s _ => rank_le_card_width _)
  choose v hv hMax using hmark
  let predicate : Unit ⊕ I → S → Prop := Sum.elim
    (fun _ s => supRank u≤supRank s)
    (fun i s => markerRank i (v i)≤markerRank i s)
  have hOpen (j : Unit ⊕ I) : PolyOpenTest141 (predicate j) := by
    cases j with
    | inl j => exact actual_support_rank_open141 _
    | inr i => exact actual_marker_rank_open141 i _
  have hEach (j : Unit ⊕ I) : ∃ s : S, s.good d ∧ predicate j s := by
    cases j with
    | inl j => exact ⟨u,hu,le_rfl⟩
    | inr i => exact ⟨v i,hv i,le_rfl⟩
  obtain ⟨a,ha,hAll⟩ := actual_max_rank_open_join_finset141 Finset.univ predicate d hG b hb
    (fun j _ => hOpen j) (fun j _ => hEach j)
  obtain ⟨w,hw,hPw,hW⟩ := actual_max_rank_open_join141 d hG P (fun s => ∀ j ∈ Finset.univ,predicate j s)
    hP (polyOpen_forall_finset141 _ predicate (fun j _ => hOpen j)) b a hb ha hPb hAll
  refine ⟨w,hw,hPw,fun s hs' => (hs s hs').trans (hW (.inl ()) (Finset.mem_univ _)),?_⟩
  exact fun i s hs' => (hMax i s hs').trans (hW (.inr i) (Finset.mem_univ _))

#print axioms exists_max_actual_rank141
#print axioms actual_support_marker_simultaneous_maxima141
end
end RectangularH3.Projective
