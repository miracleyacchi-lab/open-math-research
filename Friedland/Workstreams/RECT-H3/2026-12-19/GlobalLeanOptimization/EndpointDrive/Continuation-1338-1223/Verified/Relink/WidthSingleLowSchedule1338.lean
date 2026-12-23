import WidthCycleSchedule1338
namespace RectangularH3.WidthStep
open scoped BigOperators

/-- The singleton low exception uses the unused first high vertex as
the reserved edge endpoint. The low itself is not incident to the
reserved edge. All remaining endpoints have exactly their required
degree and no matched-pair edge occurs. -/
theorem width_single_low_schedule1338 {u k m : ℕ} (_hk:2≤k)
    (hSum : 3*k+u*(k+1)=2*m)
    (hCap1 : 2*k≤m) (hCap2 : k+1≤m) :
    ∃ f g : Fin 1⊕Fin m→WidthVertices1338 1 (u+1),
      (∀ j : Fin 1, f (.inl j)=.inl j ∧ g (.inl j)=.inr (.inr 0)) ∧
      (∀ e,pairGroup1338 (f e)≠pairGroup1338 (g e)) ∧
      (∀ i,Fintype.card {e // i=f e∨i=g e}=widthDegree1338 k i) := by
  classical
  let s : Fin 1→WidthVertices1338 1 (u+1) := Sum.inl
  let t : Fin 1→WidthVertices1338 1 (u+1) := fun _=>.inr (.inr 0)
  let rem : WidthVertices1338 1 (u+1)→ℕ := Sum.elim (fun _=>k)
    (Sum.elim (fun _=>k) (fun j=>if j=0 then k else k+1))
  have hST (e : Fin 1) : pairGroup1338 (s e)≠pairGroup1338 (t e) := by
    intro h
    simp [pairGroup1338,s,t] at h
  have hSum' : ∑ i,rem i=2*m := by
    simp [Fintype.sum_sum_type,rem]
    rw [Fin.sum_univ_succ]
    simp [Finset.sum_const,Fin.succ_ne_zero]
    omega
  have hCap (g : WidthGroups1338 1 (u+1)) :
      (∑ i : {i : WidthVertices1338 1 (u+1) // pairGroup1338 i=g},rem i.val)≤m := by
    cases g with
    | inl j =>
      let P : {i : WidthVertices1338 1 (u+1) // pairGroup1338 i=.inl j} ≃ Bool:= {
        toFun x:=match x.val with | .inl _=>false | _=>true,
        invFun b:=if b then ⟨.inr (.inl j),rfl⟩ else ⟨.inl j,rfl⟩,
        left_inv x:=by
          rcases x with ⟨x,h⟩
          rcases x with x|x|x
          · have hh : x=j := Sum.inl.inj h
            subst x; rfl
          · have hh : x=j := Sum.inl.inj h
            subst x; rfl
          · simp [pairGroup1338] at h,
        right_inv x:=by cases x <;> rfl }
      have h := Fintype.sum_equiv P (fun i=>rem i.val) (fun _=>k) (by
          intro i
          rcases i with ⟨i,h⟩
          rcases i with i|i|i
          · rfl
          · rfl
          · simp [pairGroup1338] at h)
      rw [h]
      rw [Fintype.sum_bool]
      omega
    | inr j =>
      let P : {i : WidthVertices1338 1 (u+1) // pairGroup1338 i=.inr j} ≃ Unit:= {
        toFun _:=(),
        invFun _:=⟨.inr (.inr j),rfl⟩,
        left_inv x:=by
          rcases x with ⟨x,h⟩
          rcases x with x|x|x
          · simp [pairGroup1338] at h
          · simp [pairGroup1338] at h
          · have hh : x=j := Sum.inr.inj h
            subst x;rfl,
        right_inv x:=by cases x; rfl }
      have h := Fintype.sum_equiv P (fun i=>rem i.val)
        (fun _=>if j=0 then k else k+1) (by
        intro i
        rcases i with ⟨i,h⟩
        rcases i with i|i|i
        · simp [pairGroup1338] at h
        · simp [pairGroup1338] at h
        · have hh : i=j := Sum.inr.inj h
          subst i
          rfl)
      rw [h]
      by_cases hj : j=0
      · simpa [hj] using (Nat.le_trans (Nat.le_succ k) hCap2)
      · simpa [hj] using hCap2
  have hDegree (i : WidthVertices1338 1 (u+1)) :
      Fintype.card {e : Fin 1 // i=s e∨i=t e}+rem i=widthDegree1338 k i := by
    rcases i with j|j|j
    · have h : Fintype.card {e : Fin 1 // (.inl j : WidthVertices1338 1 (u+1))=s e∨
          (.inl j : WidthVertices1338 1 (u+1))=t e}=1 := by
        simp [s,t]
      simp only [h,rem,Sum.elim_inl,widthDegree1338]
      omega
    · simp [s,t,rem,widthDegree1338]
    · by_cases hj : j=0
      · subst j
        simp [s,t,rem,widthDegree1338,Nat.add_comm]
      · simp [s,t,rem,widthDegree1338,hj]
  exact secure_join_edges1338 pairGroup1338 (widthDegree1338 k) s t hST rem hSum' hCap hDegree

#print axioms width_single_low_schedule1338
end RectangularH3.WidthStep
