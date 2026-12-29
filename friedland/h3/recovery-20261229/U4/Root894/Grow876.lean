import Orbit875
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 120000
variable {a b r h k w:ℕ} {O:Type}
variable (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)

theorem invariant876 (flag:flags875 u F k) (i:Fin r) (S T:Finset (Fin r))
    (s:i∉S) (t:i∉T) (eq:T.card=S.card) (le:S.card≤k) :
    finrank ℂ (sub875 u F i S)=finrank ℂ (sub875 u F i T) := by
  obtain ⟨p,hp⟩:=listing875 S rfl
  obtain ⟨q,hq⟩:=listing875 T eq
  have f:=flag S.card le i p q
    (fun j e=>s (hp ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,e⟩))
    (fun j e=>t (hq ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,e⟩))
  rwa [read875,read875,hp,hq] at f

theorem grow876 (flag:flags875 u F k) (i:Fin r)
    (weight:finrank ℂ (total710 u F i)=w) (diag:cell710 u F i i=0)
    (S:Finset (Fin r)) (ne:i∉S) (le:S.card≤k) :
    min w S.card≤finrank ℂ (sub875 u F i S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.mem_insert,not_or] at ne
    rw [Finset.card_insert_of_notMem hj] at le ⊢
    have small:=ih ne.2 (by omega)
    let V:=sub875 u F i S
    have mono (m:Fin r):V≤sub875 u F i (insert m S):=by
      apply Submodule.span_mono
      rintro x ⟨t,ht,eq⟩
      exact ⟨t,Finset.mem_insert_of_mem ht,eq⟩
    have up:=Submodule.finrank_mono (mono j)
    by_contra! bad
    change min w S.card≤finrank ℂ V at small
    have fixed (m:Fin r) (different:i≠m) (miss:m∉S):sub875 u F i (insert m S)≤V:=by
      have eq:=invariant876 u F flag i (insert j S) (insert m S)
        (by simp [ne.1,ne.2]) (by simp [different,ne.2])
        (by rw [Finset.card_insert_of_notMem hj,Finset.card_insert_of_notMem miss])
        (by rw [Finset.card_insert_of_notMem hj];exact le)
      by_contra wrong
      have z:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (mono m) wrong)
      omega
    have all (m:Fin r):cell710 u F m i ∈ V ∧ cell710 u F i m ∈ V:=by
      by_cases e:i=m
      · subst m;rw [diag];exact ⟨zero_mem _,zero_mem _⟩
      by_cases d:m∈S
      · exact ⟨subset_span (show cell710 u F m i ∈ rows875 u F i S from ⟨m,d,.inl rfl⟩),
          subset_span (show cell710 u F i m ∈ rows875 u F i S from ⟨m,d,.inr rfl⟩)⟩
      have mb:=Finset.mem_insert_self m S
      exact ⟨fixed m e d (subset_span ⟨m,mb,.inl rfl⟩),fixed m e d (subset_span ⟨m,mb,.inr rfl⟩)⟩
    have full:total710 u F i≤V:=by
      apply sup_le
      · apply span_le.mpr
        rintro _ ⟨m,rfl⟩
        exact (all m).1
      apply span_le.mpr
      rintro _ ⟨m,rfl⟩
      exact (all m).2
    have endpt:=Submodule.finrank_mono full
    omega
#print axioms grow876
end
end RectangularH3.PaperPencil
