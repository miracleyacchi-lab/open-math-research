import U2Exact73
import U2Incidence77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Compact (A B)
variable {a b t z : ℕ} {T : Table}
local notation "T0" => instanceTable a b t
local notation "R0" => LowLayout.rank0 a b t

def kept (T : Table) (z i : ℕ) := if CentralPlan.r T z i=0 then 0 else T.d i-CentralPlan.r T z i

def sizes (a b t : ℕ) (i : Fin a) := (instanceTable a b t).M i.val

def Rate (T : Table) (a b z : ℕ) :=
  ∀ i : Fin a,
    let n := next59 i
    let g := B i
    let d := T.d i.val
    let h := kept T z i.val
    let m := T.M i.val
    m≤b ∧ Slots m (p T z i.val) d h ∧
    m+T.M n.val+T.M g.val≤2*b ∧
    d=m+T.M n.val-b ∧ h≤m+T.M g.val-b

theorem rate (lo : 5≤a) (test : ChecksRep T0 a z) : Rate T0 a b z := by
  have ha : 3≤a := by omega
  have k (i : Fin a) : (T0).K i.val=b-(T0).M (A i).val := by
    have s1 := Exact73.forwardM (b:=b) (t:=t) i 1
    have s2 := Exact73.forwardM (b:=b) (t:=t) (next59 i) 0
    exact congrArg (fun n => b-n) (s1.trans s2)
  have cap (i : Fin a) : (T0).M i.val≤b := by
    let j := prev59 (prev59 i)
    have e : A j=i := by
      unfold A j
      rw [(cycle59 ha (prev59 i)).2.1,(cycle59 ha i).2.1]
    have g := (test j j.isLt).2.1
    rw [k,e] at g
    omega
  intro i
  dsimp only
  obtain ⟨di,ik,_,_,pk,_⟩ := test i i.isLt
  have bigger := pk i i.isLt
  have pmax : p T0 z i.val≤(T0).M i.val := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have d : (T0).d i.val=(T0).M i.val+(T0).M (next59 i).val-b := LowLayout.d_eq _
  have hK : (T0).K (next59 i).val=b-(T0).M (B i).val := k (next59 i)
  have prev : (T0).prev (next59 i).val=i.val := congrArg Fin.val (cycle59 ha i).1
  have second := (test _ (next59 i).isLt).2.2.1
  rw [prev,hK] at second
  have diff : (T0).M (next59 i).val≤(T0).M (B i).val+1 :=
    (CentralRounding.range (by omega : 0<a) R0 (next59 i).val).2.trans
      (Nat.add_le_add_right (CentralRounding.range (by omega : 0<a) R0 (B i).val).1 _)
  have pay : (T0).d i.val+kept T0 z i.val≤p T0 z i.val := by
    unfold kept
    split
    · omega
    next ne =>
      have bound := (test _ (next59 i).isLt).2.2.2.2.2.1
      rw [prev] at bound
      have s := (bound (by simp [CentralPlan.e,ne])).1
      omega
  refine ⟨cap i,⟨pmax,by omega,pay,?_⟩,by omega,d,?_⟩ <;> unfold kept <;> split <;> omega

#print axioms rate
end
end RectangularH3.U2Jan.High77
