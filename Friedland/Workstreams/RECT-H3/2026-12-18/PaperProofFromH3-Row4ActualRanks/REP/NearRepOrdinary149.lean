import BoundarySymmetryBridge139
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sigma
namespace RectangularH3.SmallWide.NearRep149
open Module Submodule RectangularH3.OddBoundary139
open scoped BigOperators

/-- Discrete concavity controls every prefix average, with no rounding. -/
theorem rank_chord {v s : ℕ} {d : ℕ→ℕ}
    (hs : s≤v) (h0 : d 0=0)
    (hc : ∀ j, j+1<v → d (j+2)+d j≤2*d (j+1)) :
    s*d v≤v*d s := by
  let D (i : ℕ) : ℤ := (d (i+1):ℤ)-d i
  have hadd (j : ℕ) (hj : j+1<v) : D (j+1)≤D j := by
    have hh := hc j hj
    change (d (j+2):ℤ)-d (j+1)≤(d (j+1):ℤ)-d j
    omega
  have hanti (i j : ℕ) : i≤j → j<v → D j≤D i := by
    induction j with
    | zero => intro h _; rw [show i=0 by omega]
    | succ j ih =>
      intro hij hj
      by_cases he : i=j+1
      · subst i; exact le_rfl
      · exact (hadd j hj).trans (ih (by omega) (by omega))
  have htel (u k : ℕ) : ∑ i ∈ Finset.range k,D (u+i) = (d (u+k):ℤ)-d u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [D,Nat.add_assoc]
      ring
  have hb (i : ℕ) (hi : i ∈ Finset.range s) :
      (∑ j ∈ Finset.range (v-s),D (s+j)) ≤ ((v-s:ℕ):ℤ)*D i := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (v-s),D i := Finset.sum_le_sum (fun j hj =>
        hanti i (s+j) (by have := Finset.mem_range.mp hi; omega)
          (by have := Finset.mem_range.mp hj; omega))
      _ = _ := by simp
  have h := Finset.sum_le_sum (s:=Finset.range s) hb
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at h
  have hinit := htel 0 s
  simp only [zero_add,h0,Nat.cast_zero,sub_zero] at hinit
  rw [htel s (v-s),hinit,Nat.add_sub_of_le hs] at h
  rw [Nat.cast_sub hs] at h
  exact_mod_cast (show (s:ℤ)*(d v:ℤ)≤(v:ℤ)*(d s:ℤ) by nlinarith only [h])

private theorem joint_submodular {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq I]
    (U : I→Submodule K V) (T Q : Finset I) :
    finrank K (joint U (T∪Q)) + finrank K (joint U (T∩Q)) ≤
      finrank K (joint U T) + finrank K (joint U Q) := by
  have h₀ : joint U (T∩Q) ≤ joint U T ⊓ joint U Q := le_inf
    (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
  have h₁ := Submodule.finrank_mono h₀
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (joint U T) (joint U Q)
  rw [show joint U (T∪Q)=joint U T⊔joint U Q from Finset.sup_union]
  omega

private def pref (n j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val<j)

private theorem pref_card {n j : ℕ} (hj : j≤n) : (pref n j).card=j := by
  simpa [pref,Nat.min_eq_right hj] using (Fin.card_filter_val_lt (n:=n) (m:=j))

/-- Symmetry under label permutations plus full total dimension implies
all rank inequalities for the projected family. -/
theorem symmetric_rank_profile {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (U : Fin n→Submodule K V)
    (sym : ∀ T Q : Finset (Fin n), T.card=Q.card → finrank K (joint U T)=finrank K (joint U Q))
    : ∃ d : ℕ→ℕ, (∀ T : Finset (Fin n), finrank K (joint U T)=d T.card) ∧ d 0=0 ∧
      (∀ j, j<n → d j≤d (j+1)) ∧ (∀ j, j+1<n → d (j+2)+d j≤2*d (j+1)) := by
  let d j := finrank K (joint U (pref n j))
  have eqd (T : Finset (Fin n)) : finrank K (joint U T)=d T.card := by
    apply sym
    exact (pref_card (by simpa using Finset.card_le_univ T)).symm
  have hm : ∀ j, j<n → d j≤d (j+1) := by
    intro j _
    apply Submodule.finrank_mono
    apply Finset.sup_mono
    intro i hi
    simp only [pref,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    omega
  have hc : ∀ j, j+1<n → d (j+2)+d j≤2*d (j+1) := by
    intro j hj
    let X := pref n j
    let i₀ : Fin n := ⟨j,by omega⟩
    let i₁ : Fin n := ⟨j+1,hj⟩
    have hn₀ : i₀∉X := by simp [X,pref,i₀]
    have hn₁ : i₁∉X := by simp [X,pref,i₁]
    have hne : i₀ ≠ i₁ := by
      intro hh
      have h := congrArg Fin.val hh
      dsimp [i₀,i₁] at h
      omega
    let A := insert i₀ X
    let B := insert i₁ X
    have hX : X.card=j := pref_card (by omega)
    have hA : A.card=j+1 := by simp [A,hn₀,hX]
    have hB : B.card=j+1 := by simp [B,hn₁,hX]
    have hI : A∩B=X := by
      ext i
      simp only [A,B,Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hi|hi,hj|hj⟩
        · exact (hne (hi.symm.trans hj)).elim
        · exact hj
        · exact hi
        · exact hi
      · intro hi
        exact ⟨Or.inr hi,Or.inr hi⟩
    have hU : (A∪B).card=j+2 := by
      have h := Finset.card_union_add_card_inter A B
      rw [hA,hB,hI,hX] at h
      omega
    have h := joint_submodular U A B
    rw [eqd (A∪B),eqd (A∩B),eqd A,eqd B,hI,hX,hA,hB,hU] at h
    omega
  have hzero : d 0=0 := by
    have he : pref n 0=∅ := by ext i; simp [pref]
    change finrank K (joint U (pref n 0))=0
    rw [he]
    change finrank K (⊥ : Submodule K V)=0
    exact finrank_bot _ _
  exact ⟨d,eqd,hzero,hm,hc⟩


/-- When a list's v ordinary middle directions already fill the available
quotient, its s selected directions yield the exact scaled rank bound. -/
theorem symmetric_list_chord {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n v δ : ℕ} (U : Fin n→Submodule K V)
    (hv : v≤n)
    (sym : ∀ T Q : Finset (Fin n), T.card=Q.card → finrank K (joint U T)=finrank K (joint U Q))
    (full : ∀ T : Finset (Fin n), T.card=v → finrank K (joint U T)=δ)
    (S : Finset (Fin n)) :
    δ*min v S.card≤v*finrank K (joint U S) := by
  obtain ⟨d,he,h0,hm,hc⟩ := symmetric_rank_profile U sym
  have hδ : d v=δ := by
    rw [← pref_card hv,← he]
    exact full _ (pref_card hv)
  rw [he]
  by_cases h : S.card≤v
  · rw [min_eq_right h,mul_comm δ]
    rw [← hδ]
    exact rank_chord h h0 (fun j hj => hc j (by omega))
  · rw [min_eq_left (by omega),mul_comm δ]
    have hle : d v≤d S.card := by
      have hx : pref n v⊆pref n S.card := by
        intro i hi
        simp only [pref,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
        omega
      have hp := Submodule.finrank_mono (Finset.sup_mono (f:=U) hx)
      change finrank K (joint U (pref n v)) ≤ finrank K (joint U (pref n S.card)) at hp
      rw [he,he,pref_card hv,pref_card (by simpa using Finset.card_le_univ S)] at hp
      exact hp
    rw [← hδ]
    exact Nat.mul_le_mul_left v hle

#print axioms rank_chord
#print axioms symmetric_rank_profile
#print axioms symmetric_list_chord
end RectangularH3.SmallWide.NearRep149


namespace RectangularH3.SmallWide.NearRep149
open Module Submodule RectangularH3.OddBoundary139
open scoped BigOperators
noncomputable section

abbrev RepLabel {G : Type*} (ns : G→ℕ) := Σ g,Fin (ns g)

private def takeList {G : Type*} {ns : G→ℕ} (T : Finset (RepLabel ns)) (g : G) :
    Finset (Fin (ns g)) := by
  classical exact Finset.univ.filter fun i => (⟨g,i⟩ : RepLabel ns) ∈ T

private theorem list_card_total {G : Type*} [Fintype G] {ns : G→ℕ}
    (T : Finset (RepLabel ns)) : T.card=∑ g,(takeList T g).card := by
  classical
  have h : (Finset.univ : Finset G).sigma (takeList T)=T := by
    ext x
    rcases x with ⟨g,i⟩
    simp [takeList]
  rw [← Finset.card_sigma,h]

/-- REP §3.3: one symmetric quota in each of the actual background lists
implies all Hall cuts on their union. This handles v=K and v=k uniformly. -/
theorem repeated_grouped_hall {F V G : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype G] {ns : G→ℕ} {v δ : ℕ}
    (U : RepLabel ns→Submodule F V) (hv : 0<v) (hsize : ∀ g,v≤ns g)
    (hbudget : Fintype.card G*v≤δ)
    (hsym : ∀ g (T Q : Finset (Fin (ns g))), T.card=Q.card →
      finrank F (joint (fun i => U ⟨g,i⟩) T)=finrank F (joint (fun i => U ⟨g,i⟩) Q))
    (hfull : ∀ g (T : Finset (Fin (ns g))), T.card=v →
      finrank F (joint (fun i => U ⟨g,i⟩) T)=δ)
    (T : Finset (RepLabel ns)) (ht : T.card≤δ) :
    T.card≤finrank F (joint U T) := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi⟩ := hT
    have hg0 : (Finset.univ : Finset G).Nonempty := ⟨i.1,Finset.mem_univ _⟩
    obtain ⟨g,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun g => (takeList T g).card) hg0
    let s := (takeList T g).card
    let Q := joint (fun i => U ⟨g,i⟩) (takeList T g)
    have hsub : Q ≤ joint U T := by
      unfold Q joint
      apply Finset.sup_le
      intro j hj
      exact Finset.le_sup (by simpa [takeList] using hj)
    have hr := symmetric_list_chord (fun i => U ⟨g,i⟩) (hsize g) (hsym g) (hfull g) (takeList T g)
    change δ*min v s≤v*finrank F Q at hr
    have hmon := Submodule.finrank_mono hsub
    by_cases h : v≤s
    · rw [min_eq_left h,mul_comm δ] at hr
      exact ht.trans ((Nat.le_of_mul_le_mul_left hr hv).trans hmon)
    · rw [min_eq_right (show s≤v by omega)] at hr
      have hcard : T.card≤Fintype.card G*s := by
        rw [list_card_total]
        calc
          _ ≤ ∑ _ : G,s := Finset.sum_le_sum (fun j hj => hmax j hj)
          _ = _ := by simp
      have hsel : Fintype.card G*s≤finrank F Q := by
        apply Nat.le_of_mul_le_mul_left _ hv
        calc
          _ = (Fintype.card G*v)*s := by ring
          _ ≤ δ*s := Nat.mul_le_mul_right _ hbudget
          _ ≤ _ := hr
      exact hcard.trans (hsel.trans hmon)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Fix one real foreground H. The independent representatives are
lifted to literal third vectors, not chosen as arbitrary combinations
of independent product marks. -/
theorem rep_complete_by_actual_thirds {F B W G : Type*} [Field F]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    [AddCommGroup W] [Module F W] [Fintype G]
    {ns : G→ℕ} {v δ : ℕ} (H : Submodule F B)
    (A : RepLabel ns→W→ₗ[F] B)
    (hv : 0<v) (hsize : ∀ g,v≤ns g) (hbudget : Fintype.card G*v≤δ)
    (hsym : let U i := LinearMap.range (H.mkQ.comp (A i)); ∀ g (T Q : Finset (Fin (ns g))),
      T.card=Q.card →
      finrank F (joint (fun i => U ⟨g,i⟩) T)=finrank F (joint (fun i => U ⟨g,i⟩) Q))
    (hfull : let U i := LinearMap.range (H.mkQ.comp (A i)); ∀ g (T : Finset (Fin (ns g))),
      T.card=v → finrank F (joint (fun i => U ⟨g,i⟩) T)=δ)
    (S : Finset (RepLabel ns)) (hS : S.card=δ) (hδ : δ=finrank F (B ⧸ H)) :
    ∃ z : (↑S : Set (RepLabel ns))→W,
      LinearIndependent F (fun i => H.mkQ (A i.val (z i))) ∧
      H ⊔ span F (Set.range (fun i => A i.val (z i)))=⊤ := by
  classical
  let U i := LinearMap.range (H.mkQ.comp (A i))
  let S' := (↑S : Set (RepLabel ns))
  have hall (T : Finset (RepLabel ns)) (hT : T⊆S) := repeated_grouped_hall U hv hsize
    hbudget hsym hfull T ((Finset.card_le_card hT).trans_eq hS)
  obtain ⟨x,hx,hmem⟩ := exists_independent_subspace_representatives U S hall
  have he (i : S') : ∃ z : W,H.mkQ (A i.val z)=x i.val :=
    LinearMap.mem_range.mp (hmem i.val i.property)
  choose z hz using he
  have hvec : (fun i : S' => H.mkQ (A i.val (z i)))=(fun i : S' => x i.val) := funext hz
  have hi : LinearIndependent F (fun i : S' => H.mkQ (A i.val (z i))) := by
    rw [hvec]
    exact hx
  have hcard : Fintype.card S'=finrank F (B ⧸ H) := by
    change Fintype.card (↑S : Set (RepLabel ns))=_
    simp [hS,hδ]
  have hp := hi.span_eq_top_of_card_eq_finrank' hcard
  let J := span F (Set.range (fun i : S' => A i.val (z i)))
  have hJ : J.map H.mkQ=⊤ := by
    dsimp [J]
    rw [Submodule.map_span,← Set.range_comp']
    exact hp
  exact ⟨z,hi,(Submodule.map_mkQ_eq_top H J).mp hJ⟩

#print axioms repeated_grouped_hall
#print axioms rep_complete_by_actual_thirds
end
end RectangularH3.SmallWide.NearRep149
