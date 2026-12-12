import ResearchVerification.Friedland.RectH2.CastlingIdentity

/-! RECT-H2 original paper 206ad431 §3.2: finite linear Hall–Rado.
We prove the representative theorem by the original tight-subset /
strict-slack induction, not by assuming an independent diagonal row.
The separate symmetry and support-intersection argument supplies its
hypotheses in the geometric application. -/
namespace ResearchVerification.Friedland.RectH2.LinearRado

open Module
open scoped BigOperators
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

/-- Sum of the actual available subspaces for a set of labels. -/
def join (L : I → Submodule ℂ E) (s : Finset I) : Submodule ℂ E :=
  ⨆ i ∈ s, L i

theorem le_join (L : I → Submodule ℂ E) {s : Finset I} {i : I}
    (hi : i ∈ s) : L i ≤ join L s :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem join_le (L : I → Submodule ℂ E) (s : Finset I)
    (P : Submodule ℂ E) (h : ∀ i ∈ s, L i ≤ P) : join L s ≤ P := by
  exact iSup_le (fun _i => iSup_le (fun hi => h _i hi))

theorem join_mono (L : I → Submodule ℂ E) {s t : Finset I}
    (hst : s ⊆ t) : join L s ≤ join L t :=
  join_le L s _ (fun _i hi => le_join L (hst hi))

theorem join_empty (L : I → Submodule ℂ E) :
    join L ∅ = ⊥ := by simp [join]

theorem join_singleton [DecidableEq I] (L : I → Submodule ℂ E) (i : I) :
    join L {i} = L i := by
  apply le_antisymm
  · apply join_le
    intro j hj
    rw [Finset.mem_singleton.mp hj]
  · exact le_join L (Finset.mem_singleton_self i)

theorem join_union [DecidableEq I] (L : I → Submodule ℂ E) (s t : Finset I) :
    join L (s ∪ t) = join L s ⊔ join L t := by
  apply le_antisymm
  · apply join_le
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (le_join L hi).trans le_sup_left
    · exact (le_join L hi).trans le_sup_right
  · apply sup_le
    · exact join_mono L Finset.subset_union_left
    · exact join_mono L Finset.subset_union_right

theorem join_quotient (L : I → Submodule ℂ E) (s : Finset I)
    (P : Submodule ℂ E) :
    join (fun i => (L i).map P.mkQ) s = (join L s).map P.mkQ := by
  simp only [join,Submodule.map_iSup]

/-- The rank bound in the quotient. This is the already proved
fixed-map castling identity for the quotient map. -/
theorem quotient_budget [FiniteDimensional ℂ E] (P T : Submodule ℂ E) :
    finrank ℂ (P ⊔ T : Submodule ℂ E) ≤
      finrank ℂ P + finrank ℂ (T.map P.mkQ) := by
  have H := CastlingIdentity.fixed_rank_identity P.mkQ (P ⊔ T)
  rw [Submodule.ker_mkQ,LinearMap.range_domRestrict,
    Submodule.map_sup,Submodule.mkQ_map_self,bot_sup_eq] at H
  omega

/-- Finite-set version of linear independence, allowing an ambient
index type larger than the chosen labels. -/
def IndependentOn (s : Finset I) (f : I → E) : Prop :=
  ∀ c : I → ℂ, (∑ i ∈ s, c i • f i)=0 → ∀ i ∈ s, c i=0

def Selection (L : I → Submodule ℂ E) (s : Finset I) : Prop :=
  ∃ f : I → E, (∀ i ∈ s, f i ∈ L i) ∧ IndependentOn s f

def Hall (L : I → Submodule ℂ E) (s : Finset I) : Prop :=
  ∀ t : Finset I, t ⊆ s → t.card ≤ finrank ℂ (join L t)

/-- Lift quotient representatives and append to any independent
representatives in P. The proof uses literal linear combinations. -/
theorem merge_selection [DecidableEq I]
    (L : I → Submodule ℂ E) (s t : Finset I) (hd : Disjoint s t)
    (P : Submodule ℂ E)
    (f : I → E) (hf : ∀ i ∈ s, f i ∈ L i)
    (hfP : ∀ i ∈ s, f i ∈ P) (hfi : IndependentOn s f)
    (hg : Selection (fun i => (L i).map P.mkQ) t) :
    Selection L (s ∪ t) := by
  classical
  obtain ⟨g,hg, hgi⟩ := hg
  have hlift : ∀ i ∈ t, ∃ v : E, v ∈ L i ∧ P.mkQ v=g i := by
    intro i hi
    exact Submodule.mem_map.mp (hg i hi)
  choose v hv hq using hlift
  let g' : I → E := fun i => if hi : i ∈ t then v i hi else 0
  have hg'mem (i : I) (hi : i ∈ t) : g' i ∈ L i := by
    simpa only [g',dif_pos hi] using hv i hi
  have hg'q (i : I) (hi : i ∈ t) : P.mkQ (g' i)=g i := by
    simpa only [g',dif_pos hi] using hq i hi
  let w : I → E := fun i => if i ∈ s then f i else g' i
  have hws (i : I) (hi : i ∈ s) : w i=f i := by simp [w,hi]
  have hwt (i : I) (hi : i ∈ t) : w i=g' i := by
    have hn : i ∉ s := fun hs => Finset.disjoint_left.mp hd hs hi
    simp [w,hn]
  refine ⟨w,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [hws i hi]
      exact hf i hi
    · rw [hwt i hi]
      exact hg'mem i hi
  · intro c hc
    rw [Finset.sum_union hd] at hc
    have hsEq :
        (∑ i ∈ s,c i • w i) = ∑ i ∈ s,c i • f i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hws i hi]
    have htEq :
        (∑ i ∈ t,c i • w i) = ∑ i ∈ t,c i • g' i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hwt i hi]
    rw [hsEq,htEq] at hc
    have hs0 : P.mkQ (∑ i ∈ s,c i • f i)=0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hz : P.mkQ (f i)=0 := by
        apply LinearMap.mem_ker.mp
        rw [Submodule.ker_mkQ]
        exact hfP i hi
      rw [map_smul,hz,smul_zero]
    have H := congrArg P.mkQ hc
    rw [map_add,hs0,zero_add,map_zero,map_sum] at H
    have hquot : (∑ i ∈ t,c i • g i)=0 := by
      calc
        _ = ∑ i ∈ t,P.mkQ (c i • g' i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul,hg'q i hi]
        _ = 0 := H
    have hct := hgi c hquot
    have ht0 : (∑ i ∈ t,c i • g' i)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hct i hi,zero_smul]
    rw [ht0,add_zero] at hc
    have hcs := hfi c hc
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hcs i hi
    · exact hct i hi

/-- Linear Hall–Rado, with no hypothesis of genericity or a fixed
dimension on the ambient finite-dimensional vector space. The
ambient type is generalized so the recursion can pass to quotients. -/
theorem rado_aux (I : Type) [DecidableEq I] (n : ℕ) :
    ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (L : I → Submodule ℂ E) (s : Finset I),
      s.card=n → Hall L s → Selection L s := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ L s hn hall
    by_cases hs : s=∅
    · subst s
      refine ⟨fun _ => 0,?_,?_⟩
      · simp
      · simp [IndependentOn]
    have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    by_cases tight : ∃ a : Finset I, a ⊆ s ∧ a.Nonempty ∧
        a.card<s.card ∧ finrank ℂ (join L a)=a.card
    · obtain ⟨a,ha,hane,hac,hat⟩ := tight
      let t := s \ a
      let P := join L a
      have htc : t.card<n := by
        have H := Finset.card_sdiff_add_card_eq_card ha
        have Hpos := Finset.card_pos.mpr hane
        change t.card+a.card=s.card at H
        omega
      have hdis : Disjoint a t := by
        apply Finset.disjoint_left.mpr
        intro i hi hit
        exact (Finset.mem_sdiff.mp hit).2 hi
      have hta : t ⊆ s := fun i hi => (Finset.mem_sdiff.mp hi).1
      have hHa : Hall L a := fun b hb => hall b (hb.trans ha)
      obtain ⟨f,hf,hfi⟩ := ih a.card (by omega) E L a rfl hHa
      have hP (i : I) (hi : i ∈ a) : f i ∈ P :=
        le_join L hi (hf i hi)
      have hHq : Hall (fun i => (L i).map P.mkQ) t := by
        intro b hb
        have hbS : b ⊆ s := hb.trans hta
        have hdb : Disjoint a b := by
          apply Finset.disjoint_left.mpr
          intro i hi hib
          exact (Finset.mem_sdiff.mp (hb hib)).2 hi
        have hU := hall (a ∪ b) (Finset.union_subset ha hbS)
        rw [Finset.card_union_of_disjoint hdb,join_union] at hU
        have H := quotient_budget P (join L b)
        change a.card+b.card ≤ finrank ℂ (P ⊔ join L b : Submodule ℂ E) at hU
        change finrank ℂ P=a.card at hat
        rw [join_quotient]
        omega
      have hq := ih t.card htc (E ⧸ P) (fun i => (L i).map P.mkQ) t rfl hHq
      have hout := merge_selection L a t hdis P f hf hP hfi hq
      have hu : a ∪ t=s := by
        rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset ha
      rwa [hu] at hout
    · obtain ⟨i,hi⟩ := hsne
      let a : Finset I := {i}
      let t := s \ a
      have ha : a ⊆ s := by
        intro j hj
        have hj' : j=i := Finset.mem_singleton.mp hj
        rwa [hj']
      have hapos : a.card=1 := by simp [a]
      have htc : t.card<n := by
        have H := Finset.card_sdiff_add_card_eq_card ha
        change t.card+a.card=s.card at H
        omega
      have hdis : Disjoint a t := by
        apply Finset.disjoint_left.mpr
        intro j hj hjt
        exact (Finset.mem_sdiff.mp hjt).2 hj
      have hta : t ⊆ s := fun j hj => (Finset.mem_sdiff.mp hj).1
      have hiL := hall a ha
      change a.card ≤ finrank ℂ (join L {i}) at hiL
      rw [join_singleton,hapos] at hiL
      have hne : L i ≠ ⊥ := by
        intro hz
        rw [hz,finrank_bot] at hiL
        omega
      have hex : ∃ x : E, x ∈ L i ∧ x ≠ 0 := by
        by_contra! h
        apply hne
        apply le_antisymm _ bot_le
        intro x hx
        rw [h x hx]
        exact Submodule.zero_mem _
      obtain ⟨x,hx,hx0⟩ := hex
      let P := Submodule.span ℂ ({x} : Set E)
      have hPdim : finrank ℂ P=1 := finrank_span_singleton hx0
      let f : I → E := fun _ => x
      have hf (j : I) (hj : j ∈ a) : f j ∈ L j := by
        have hji : j=i := Finset.mem_singleton.mp hj
        simpa only [f,hji] using hx
      have hfP (j : I) (_hj : j ∈ a) : f j ∈ P := by
        change x ∈ Submodule.span ℂ ({x} : Set E)
        exact Submodule.subset_span (by simp)
      have hfi : IndependentOn a f := by
        intro c hc j hj
        have hji : j=i := Finset.mem_singleton.mp hj
        have hc' : c i • x=0 := by simpa [a,f] using hc
        rw [hji]
        exact (smul_eq_zero.mp hc').resolve_right hx0
      have hHq : Hall (fun j => (L j).map P.mkQ) t := by
        intro b hb
        by_cases hb0 : b=∅
        · subst b
          simp
        have hbS : b ⊆ s := hb.trans hta
        have hbc : b.card<s.card := (Finset.card_le_card hb).trans_lt (by omega)
        have hbne := Finset.nonempty_iff_ne_empty.mpr hb0
        have hB := hall b hbS
        have hstrict : b.card<finrank ℂ (join L b) := by
          by_contra! hbad
          exact tight ⟨b,hbS,hbne,hbc,by omega⟩
        have H := quotient_budget P (join L b)
        have hle : finrank ℂ (join L b) ≤ finrank ℂ
            (P ⊔ join L b : Submodule ℂ E) := Submodule.finrank_mono le_sup_right
        rw [join_quotient]
        omega
      have hq := ih t.card htc (E ⧸ P) (fun j => (L j).map P.mkQ) t rfl hHq
      have hout := merge_selection L a t hdis P f hf hfP hfi hq
      have hu : a ∪ t=s := by
        rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset ha
      rwa [hu] at hout

/-- A genuine independent representative from every member of a
finite collection satisfying the linear Hall dimension inequalities. -/
theorem independent_representatives [DecidableEq I] [Fintype I]
    [FiniteDimensional ℂ E] (L : I → Submodule ℂ E)
    (h : ∀ s : Finset I, s.card ≤ finrank ℂ (join L s)) :
    ∃ f : I → E, (∀ i, f i ∈ L i) ∧ LinearIndependent ℂ f := by
  obtain ⟨f,hf,hfi⟩ := rado_aux I (Finset.univ : Finset I).card E L
    Finset.univ rfl (fun s _ => h s)
  refine ⟨f,fun i => hf i (Finset.mem_univ i),?_⟩
  exact Fintype.linearIndependent_iff.mpr
    (fun c hc i => hfi c hc i (Finset.mem_univ i))

#print axioms quotient_budget
#print axioms merge_selection
#print axioms rado_aux
#print axioms independent_representatives
end ResearchVerification.Friedland.RectH2.LinearRado
