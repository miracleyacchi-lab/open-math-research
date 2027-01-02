import U2Supp77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 52000
set_option maxHeartbeats 13000000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

abbrev ChartPair (T:Table) (b c n z:ℕ) (i:Fin a) :=
  Pair (Fin n) b c (site T z i.val) (Spare T a z i.val) (flexible T a z i.val)
def killedGroup (i:Fin a) : Fin a := ⟨(i.val+2)%a,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem kill_block (u:Idx T a ↪ Fin n) (slots:SlotsOf T a n u)
    (E:ChartPair T b c n z i)
    (h:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) E)
    (Y:Matrix (Fin n) (Fin b) ℂ) :
    span ℂ (Set.range (fun j=>Y (E.left.kill j)))=blocks u Y (killedGroup i) := by
  obtain ⟨w,o,ho,rfl⟩:=h
  have ha : 0<a := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have size : T.M (i.val+2)=T.M (killedGroup i).val := by
    rw [w.mass]
    exact (periodic ha n _).symm
  let e := finCongr size
  have pos (j : Fin (T.M (i.val+2))) :
      (make w o).left.kill j=u ⟨killedGroup i,e j⟩ := by
    apply Fin.ext
    rw [(addresses w o ho).1,slots]
    unfold addr
    rw [Nat.zero_add,Nat.mod_eq_of_lt (killedGroup i).isLt]
    rfl
  unfold blocks
  congr 1
  apply Set.ext
  intro y
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨e j,congrArg Y (pos j).symm⟩
  rintro ⟨j,rfl⟩
  obtain ⟨k,rfl⟩:=e.surjective j
  exact ⟨k,congrArg Y (pos k)⟩

theorem kill_preserved (u:Idx T a ↪ Fin n) (slots:SlotsOf T a n u)
    (E:ChartPair T b c n z i)
    (h:Prescribed (T:=T) (a:=a) (z:=z) (i:=i.val) E)
    (Y Y':Matrix (Fin n) (Fin b) ℂ) (eq:blocks u Y'=blocks u Y)
    (q:E.left.IsQuotient Y) :
    LinearMap.ker (E.left.projection Y)=span ℂ (Set.range (fun j=>Y' (E.left.kill j))) := by
  rw [q.2.2,kill_block u slots E h Y,kill_block u slots E h Y',eq]

local notation "R8" => instanceTable 8 20000 13337

theorem obstruction8 {U:Fin 8 → Submodule ℂ (C 20000)}
    (D:Assembly R8 8 20000 z U) (u:Idx R8 8 ↪ Fin n) (Y:Matrix (Fin n) (Fin 20000) ℂ) :
    ¬Regular (D.rebase u Y) := by
  apply D.changed_basis_required u Y (by decide) 0
  · change 20000<(R8).M 0 + (R8).M 1
    decide +kernel
  · change p R8 z 0 < (R8).M 0
    have a:(R8).M 0=12500 := by decide +kernel
    have b:(R8).C 0=46676 := by decide +kernel
    have d:(R8).d 0=5000 := by decide +kernel
    unfold p q
    rw [a,b,d]
    omega

theorem obstruction_realized :
    ∃ (z:ℕ) (V:Data (expected 8 20000 (8+20000-2+13337)) 20000 (8+20000-2+13337) ℂ)
      (u:Idx R8 8 ↪ Fin (expected 8 20000 (8+20000-2+13337)))
      (D:Assembly R8 8 20000 z (blocks u V.A)),
      Regular V.A ∧ blocks u (D.rebase u V.A)=blocks u V.A ∧
      ¬Regular (D.rebase u V.A) := by
  obtain ⟨z,_,_,_,_,V,_,h,_,_,⟨u,_,D,_⟩,_⟩:=aligned8
  exact ⟨z,V,u,D,h,D.blocks_eq u V.A,obstruction8 D u V.A⟩

#print axioms kill_block
#print axioms kill_preserved
#print axioms obstruction8
#print axioms obstruction_realized
end
end RectangularH3.U2Jan.High77
