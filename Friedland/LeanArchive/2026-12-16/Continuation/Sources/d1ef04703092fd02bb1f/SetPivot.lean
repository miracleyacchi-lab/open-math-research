import GenericPivots

/-! Index the generic pivot line by m-subsets, then use the checked
Kneser swap lemma to obtain a disjoint polarized two-relation block. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {A B R S : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype S]
variable [DecidableEq A] [DecidableEq B] [DecidableEq R] [DecidableEq S]

abbrev Mrecv (S : Type*) [Fintype S] (p : R) := Mset (Except p) (Fintype.card S)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
def recvEquiv {p : R} (q : Mrecv S p) : S ≃ ↥q.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,q.property])

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
def recvEmb {p : R} (q : Mrecv S p) : S ↪ R :=
  ⟨fun t => (recvEquiv q t).val.val,
    fun _ _ h => (recvEquiv q).injective (Subtype.ext (Subtype.ext h))⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
theorem recv_range {p : R} (q : Mrecv S p) (k : R) :
    k ∈ Set.range (recvEmb q) ↔ ∃ r : Except p, r ∈ q.val ∧ r.val=k := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨(recvEquiv q t).val,(recvEquiv q t).property,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨t,ht⟩ := (recvEquiv q).surjective ⟨r,hr⟩
    exact ⟨t,congrArg (fun i : ↥q.val => i.val.val) ht⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
theorem recv_ne {p : R} (q : Mrecv S p) (t : S) : recvEmb q t ≠ p :=
  (recvEquiv q t).val.property

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
def extendPivot (e : S ↪ R) (p : R) (h : ∀ t, e t ≠ p) : (S ⊕ Unit) ↪ R where
  toFun := oneTag e p
  inj' := by
    rintro (u|⟨⟩) (v|⟨⟩) he
    · exact congrArg Sum.inl (e.injective he)
    · exact (h u he).elim
    · exact (h v he.symm).elim
    · rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
def offEmb (s : S → R) (p : R) (h : Function.Injective (oneTag s p)) : S ↪ Except p :=
  ⟨fun t => ⟨s t,fun ht => by
    have he := h (show oneTag s p (.inl t) = oneTag s p (.inr ()) from ht)
    cases he⟩,fun _ _ he => Sum.inl.inj (h (congrArg Subtype.val he))⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
def recvSet (s : S → R) (p : R) (h : Function.Injective (oneTag s p)) : Mrecv S p :=
  ⟨Finset.univ.map (offEmb s p h),by simp⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
theorem recvSet_range (s : S → R) (p : R) (h : Function.Injective (oneTag s p)) :
    Set.range (recvEmb (recvSet s p h)) = Set.range s := by
  ext r
  rw [recv_range]
  constructor
  · rintro ⟨q,hq,hqr⟩
    change q ∈ Finset.univ.map (offEmb s p h) at hq
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hq
    exact ⟨t,(congrArg Subtype.val ht).trans hqr⟩
  · rintro ⟨t,rfl⟩
    exact ⟨offEmb s p h t, Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩,rfl⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [DecidableEq S] in
theorem recv_disjoint {p : R} {u v : Mrecv S p} (h : Disjoint u.val v.val)
    (t t' : S) : recvEmb u t ≠ recvEmb v t' := by
  intro hEq
  have he : (recvEquiv u t).val = (recvEquiv v t').val := Subtype.ext hEq
  exact (Finset.disjoint_left.mp h) (recvEquiv u t).property (he.symm ▸ (recvEquiv v t').property)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] in
theorem doubleTag_inj (s : Fin 2 → S ↪ R) (p : R)
    (hp : ∀ i t, s i t ≠ p) (hd : ∀ t t', s 0 t ≠ s 1 t') :
    Function.Injective (doubleTag (fun i => s i) p) := by
  rintro (⟨i,t⟩|⟨⟩) (⟨i',t'⟩|⟨⟩) h
  · fin_cases i <;> fin_cases i'
    · exact congrArg Sum.inl (Prod.ext rfl ((s 0).injective h))
    · exact (hd t t' h).elim
    · exact (hd t' t h.symm).elim
    · exact congrArg Sum.inl (Prod.ext rfl ((s 1).injective h))
  · exact (hp i t h).elim
  · exact (hp i' t' h.symm).elim
  · rfl

theorem disjoint_choice {z : Vars A B R → ℂ} {s : Fin 2 → S → R} {p : R}
    (hR : 2*Fintype.card S+2 ≤ Fintype.card R)
    (hG : GaleDirect (doubleTag s p) doubleWeight (Xat z) (Yat z))
    (hW : Module.finrank ℂ (radSpace z) = 2*Fintype.card S+1)
    (hN : ∀ q, Module.finrank ℂ (normal z q) = 2)
    (hD : ∀ e : S ↪ R, Direct e (Xat z) (Yat z))
    (hO : ∀ e : (S ⊕ Unit) ↪ R, Module.finrank ℂ (oneKer z (fun t => e (.inl t))
      (e (.inr ()))) ≤ 1) :
    ∃ e : Double S ↪ R, GaleDirect e doubleWeight (Xat z) (Yat z) := by
  classical
  have hx : 2*Fintype.card S+1 ≤ Fintype.card (Except p) := by rw [except_card]; omega
  let L (q : Mrecv S p) := pivotLine z p (recvEmb q)
  have hL (q : Mrecv S p) : Module.finrank ℂ (L q) = 1 := by
    let e := extendPivot (recvEmb q) p (recv_ne q)
    have ho := hO e
    change Module.finrank ℂ (oneKer z (recvEmb q) p) ≤ 1 at ho
    rw [oneKer_dim z (recvEmb q) p (hD (recvEmb q))] at ho
    exact le_antisymm ho (line_dim_lower (recvEmb q) p hW.le
      (normalSum_ge z (recvEmb q) (hD (recvEmb q)) (fun t => (hN _).ge)) (hN p).ge)
  obtain ⟨hInit,hd⟩ := overlap_lines s p hG hW.le hN
  let a (i : Fin 2) : Mrecv S p :=
    recvSet (s i) p (oneTag_inj_of_line (s i) p (double_direct hG i) hN (hInit i))
  have hA (i : Fin 2) : L (a i) = pivotLine z p (s i) := by
    unfold L pivotLine
    rw [normalSum_eq_of_range _ _ (recvSet_range _ _ _)]
  obtain ⟨q,r,hq,hr⟩ := disjoint_receivers_two_lines hx L hL
    (s := a 0) (t := a 1) (by rwa [hA 0,hA 1])
  let t (i : Fin 2) : S ↪ R := if i=0 then recvEmb q else recvEmb r
  have htP (i : Fin 2) (j : S) : t i j ≠ p := by
    fin_cases i
    · exact recv_ne q j
    · exact recv_ne r j
  have htD (u v : S) : t 0 u ≠ t 1 v := recv_disjoint hq u v
  have he := doubleTag_inj t p htP htD
  exact ⟨⟨doubleTag (fun i => t i) p,he⟩,
    double_of_disjoint (fun i => hD (t i)) hr⟩

#print axioms disjoint_choice
end
end RectangularH3.Gale
