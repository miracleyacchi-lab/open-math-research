import U2Pack82
import U2Labels82
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
open RectangularH3.DuetU2 Global78 Assembly Glue78 Glue78.Relax
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 3000000
namespace Tangent82
variable {a b c t n z : ℕ} {T : Table} {i : Fin a}

variable (u:Idx T a ↪ Fin n) (Y:Matrix (Fin n) (Fin b) ℂ) (Z:Matrix (Fin n) (Fin c) ℂ)
    (E:Nets T a b c n z) (V:Data n b c ℂ) (x:Coord → ℂ)

theorem next_val (i:Fin a) : (next59 i).val=(i.val+1)%a := by
  simp only [next59]
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [show i.val+1=a by omega,Nat.mod_self]

theorem right_rows (slots:SlotsOf T a n u)
    (L:ChartPair T b c n z i)
    (h:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) L) :
    span ℂ (Set.range (fun j=>Z (L.right.kill j))) ≤
      blocks u Z (killedGroup i) ⊔ blocks u Z (next59 i) := by
  obtain ⟨w,o,ho,rfl⟩:=h
  have ha : 0<a := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨v,rfl⟩ := (finSumFinEquiv (m:=T.M (i.val+2)) (n:=T.M (i.val+1))).surjective j
  rcases v with v|v
  · apply mem_sup_left
    have size : T.M (i.val+2)=T.M (killedGroup i).val := by
      rw [w.mass]
      exact (periodic ha n _).symm
    apply subset_span
    refine ⟨finCongr size v,congrArg Z (Fin.ext ?_)⟩
    rw [(addresses w o ho).2.1,slots]
    unfold addr
    rw [Nat.zero_add,Nat.mod_eq_of_lt (killedGroup i).isLt]
    rfl
  · apply mem_sup_right
    have size : T.M (i.val+1)=T.M (next59 i).val := by
      rw [w.mass,next_val]
      exact (periodic ha n _).symm
    apply subset_span
    refine ⟨finCongr size v,congrArg Z (Fin.ext ?_)⟩
    rw [(addresses w o ho).2.2.1,slots]
    unfold addr
    rw [Nat.zero_add,Nat.mod_eq_of_lt (next59 i).isLt]
    exact congrArg (fun k=>k*n/a+v.val) (next_val i)

theorem inY (ha:3≤a) (cs:Charts78 u V x Y E) (eq:blocks u Y=blocks u V.A) (i:Fin a) (y:C b)
    (h:(projY Y E i).mulVec y=0) : y∈span ℂ (atIdx u Y '' {j| group j=i}) := by
  simp only [group]
  rw [image_block u Y (fun j=>back j=i) (back_iff ha i),eq,←(cs i).2.2.2.2]
  rw [projY,LinearMap.toMatrix'_mulVec] at h
  exact h

theorem inZ (ha:3≤a) (slots:SlotsOf T a n u) (cs:Charts78 u V x Y E) (reg:Regular Z) (i:Fin a) (w:C c)
    (h:(projZ Z E i).mulVec w=0) : w∈span ℂ (atIdx u Z '' {j| group j=i}) ⊔
      span ℂ (atIdx u Z '' {j| next59 (group j)=i}) := by
  simp only [group]
  rw [image_block u Z (fun j=>back j=i) (back_iff ha i),
      image_block u Z (fun j=>next59 (back j)=i) (step_iff ha i)]
  apply right_rows u Z slots (E i).pair (cs i).2.1.1
  rw [←Chart.kernel _ _ (pivot_regular _ reg)]
  rw [projZ,LinearMap.toMatrix'_mulVec] at h
  exact h

theorem ontoZ (reg:Regular Z) (i:Fin a) : Function.Surjective (projZ Z E i).mulVec := by
  intro v
  obtain ⟨w,rfl⟩:=Chart.onto (E i).pair.right Z (pivot_regular _ reg) v
  exact ⟨w,LinearMap.toMatrix'_mulVec _ _⟩

theorem adjacent (ha:3≤a) (test:ChecksRep T a z) (cs:Charts78 u V x Y E)
    (eq:blocks u Y=blocks u V.A) (reg:Regular V.A) (j:Fin a) :
    blocks u Y j ⊔ blocks u Y (next59 j) = ⊤ := by
  rw [eq]
  have ne:next59 j ≠ j := (cycle59 ha _).2.2.2.1
  apply sum_rows _ _ reg _ _ (Ne.symm ne)
  let i := back j
  have hj:killedGroup i=j:=((back_iff ha i j).mp rfl).symm
  obtain ⟨w,_,_,_⟩:=(cs i).2.1.1
  have step:T.M (i.val+2)=T.M j.val := by
    rw [w.mass]
    have h : M a n (i.val+2) = M a n (killedGroup i).val :=
      (periodic (by omega:0<a) n _).symm
    rwa [hj] at h
  have q:=w.left
  change T.M (i.val+2)+T.K i.val=b at q
  have pk:=(test _ (next59 j).isLt).2.2.2.2.1 _ i.isLt
  have m:p T z (next59 j).val≤T.M (next59 j).val:=(Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have le:T.K i.val ≤ T.M (next59 j).val := (Nat.le_add_right _ _).trans (pk.trans m)
  omega

theorem covers (ha:3≤a) (test:ChecksRep T a z) (cs:Charts78 u V x Y E)
    (eq:blocks u Y=blocks u V.A) (reg:Regular V.A) (s:Idx T a → ℂ)
    (sep:∀ j:Fin a, Function.Injective (fun r=>s ⟨j,r⟩)) (q:Idx T a) :
    span ℂ (atIdx u Y '' {j|j=q ∨ (group j=group q ∧ s j≠s q)}) ⊔
    span ℂ (atIdx u Y '' {j|group j=next59 (group q)}) = ⊤ := by
  obtain ⟨i,r⟩:=q
  rw [eq_top_iff,←adjacent u Y E V x ha test cs eq reg i]
  apply sup_le_sup
  · apply span_mono
    rintro _ ⟨j,rfl⟩
    refine ⟨⟨i,j⟩,?_,rfl⟩
    by_cases h:j=r
    · exact Or.inl (by rw [h])
    exact Or.inr ⟨rfl,fun h'=>h (sep i h')⟩
  · apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨next59 i,j⟩,(step_back ha i).symm,rfl⟩

#print axioms covers
#print axioms inZ
#print axioms inY
#print axioms ontoZ

end Tangent82
end
end RectangularH3.U2Jan.High77
