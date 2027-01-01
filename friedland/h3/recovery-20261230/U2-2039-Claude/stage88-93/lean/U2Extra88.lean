import U2Bound87
import DuetU2.GroupEmbed2
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
section
variable {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {s z n:ℕ}

theorem extend88 (S:Submodule ℂ V) {I:Type} [Fintype I] [DecidableEq I]
    (D:I→Set V) (nz:∀i,(D i).Nonempty)
    (h:∀T:Finset I,n+T.card≤finrank ℂ ↥(S ⊔ T.sup (fun i=>span ℂ (D i))) + Fintype.card I):
    ∃f:I→V,(∀i,f i∈D i) ∧ n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range f)):=by
  let e:=finrank ℂ S+Fintype.card I-n
  have he:n≤finrank ℂ S+Fintype.card I:=by
    have h1:=h ∅
    rw [Finset.sup_empty,sup_bot_eq,Finset.card_empty,Nat.add_zero] at h1
    exact h1
  have test:∀T:Finset I,T.card≤finrank ℂ ((T.sup fun i=>span ℂ (D i)).map S.mkQ)+e:=by
    intro T
    have f:=finrank_map_mkQ_add S (T.sup fun i=>span ℂ (D i))
    rw [sup_comm] at f
    have ht:=h T
    unfold e
    omega
  obtain ⟨f,hf,hc⟩:=fill_slots S D nz e test
  refine ⟨f,hf,?_⟩
  have fs:=finrank_map_mkQ_add S (span ℂ (Set.range f))
  rw [sup_comm] at fs
  unfold e at hc
  omega

theorem two88 (S A B:Submodule ℂ V)
    (h0:n≤finrank ℂ S+s+z)
    (ha:0<s→n≤finrank ℂ ↥(S ⊔ A)+z)
    (hb:0<z→n≤finrank ℂ ↥(S ⊔ B)+s)
    (hab:0<s→0<z→n≤finrank ℂ ↥(S ⊔ (A ⊔ B))):
    ∃f:Fin s ⊕ Fin z→V,(∀i,f (.inl i)∈A) ∧ (∀j,f (.inr j)∈B) ∧
      n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range f)):=by
  classical
  let D:Fin s ⊕ Fin z→Set V:=Sum.elim (fun _=>A) (fun _=>B)
  have nz:∀i,(D i).Nonempty:=by
    rintro (i|i)
    · exact ⟨0,A.zero_mem⟩
    exact ⟨0,B.zero_mem⟩
  suffices h:∀T:Finset (Fin s ⊕ Fin z),n+T.card≤finrank ℂ ↥(S ⊔ T.sup (fun i=>span ℂ (D i))) +
      Fintype.card (Fin s ⊕ Fin z) by
    obtain ⟨f,hf,hc⟩:=extend88 S D nz h
    exact ⟨f,fun i=>hf (.inl i),fun j=>hf (.inr j),hc⟩
  intro T
  let U:=T.sup fun i=>span ℂ (D i)
  have ht:=T.card_le_univ
  simp only [Fintype.card_sum,Fintype.card_fin] at ht ⊢
  change n+T.card≤finrank ℂ ↥(S ⊔ U)+(s+z)
  have first (i:Fin s) (hi:Sum.inl i∈T) : A≤U:=by
    have h:=Finset.le_sup (f:=fun k=>span ℂ (D k)) hi
    exact (show A≤span ℂ (D (.inl i)) from fun _ a=>subset_span a).trans h
  have second (j:Fin z) (hj:Sum.inr j∈T) : B≤U:=by
    have h:=Finset.le_sup (f:=fun k=>span ℂ (D k)) hj
    exact (show B≤span ℂ (D (.inr j)) from fun _ a=>subset_span a).trans h
  by_cases a:∃i:Fin s,Sum.inl i∈T
  · obtain ⟨i,hi⟩:=a
    by_cases b:∃j:Fin z,Sum.inr j∈T
    · obtain ⟨j,hj⟩:=b
      have h:=(hab (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt)).trans
        (Submodule.finrank_mono (sup_le_sup_left (sup_le (first i hi) (second j hj)) S))
      omega
    have hs:T.card≤s:=by
      let f:Fin s↪Fin s ⊕ Fin z:=⟨Sum.inl,Sum.inl_injective⟩
      have sub:T⊆Finset.univ.map f:=by
        rintro (i|j) hij
        · exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
        exact (b ⟨j,hij⟩).elim
      simpa using Finset.card_le_card sub
    have h:=(ha (Nat.zero_lt_of_lt i.isLt)).trans
      (Nat.add_le_add_right (Submodule.finrank_mono (sup_le_sup_left (first i hi) S)) z)
    omega
  by_cases b:∃j:Fin z,Sum.inr j∈T
  · obtain ⟨j,hj⟩:=b
    have hz:T.card≤z:=by
      let f:Fin z↪Fin s ⊕ Fin z:=⟨Sum.inr,Sum.inr_injective⟩
      have sub:T⊆Finset.univ.map f:=by
        rintro (i|j) hij
        · exact (a ⟨i,hij⟩).elim
        exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
      simpa using Finset.card_le_card sub
    have h:=(hb (Nat.zero_lt_of_lt j.isLt)).trans
      (Nat.add_le_add_right (Submodule.finrank_mono (sup_le_sup_left (second j hj) S)) s)
    omega
  have eq:T=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    rintro (i|j) hij
    · exact a ⟨i,hij⟩
    exact b ⟨j,hij⟩
  have h:=Submodule.finrank_mono (show S≤S ⊔ U from le_sup_left)
  rw [eq,Finset.card_empty]
  omega

end
#print axioms extend88
#print axioms two88
end
end RectangularH3.U2Jan
