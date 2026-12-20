import G29FullPairRoles
import G29FullPairTransport1011
namespace RectangularH3.External.G29.FullPairRoles
open RectangularH3.Packet FullPair1011
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

def relabel (b : Fin 32) : Fin 608 ≃ Fin 608 := roleLabels.symm.trans (allRoles b)

theorem allRoles_first (b : Fin 32) (i : Fin 26) :
    allRoles b (Fin.castAdd 582 i)=firstRole b i := by
  unfold allRoles
  rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem relabel_first (b : Fin 32) (i : Fin 26) :
    relabel b (labOf (Fin.castAdd 582 i)) = firstRole b i := by
  unfold relabel
  rw [Equiv.trans_apply]
  change allRoles b (roleOf (labOf (Fin.castAdd 582 i))) = _
  rw [role_roundtrip,allRoles_first]

def centerRole (s : Fin 2) : Fin 26 := if s=0 then 18 else 4
def leafRole (s : Fin 2) (i : Fin 4) : Fin 26 :=
  ⟨(centerRole s).val+i.val+1,by
    have hi := i.isLt
    unfold centerRole
    split <;> omega⟩

def realizedOwnerRole (s : Fin 2) (i : Fin 9) : Fin 26 :=
  ⟨(ownerRole s i).val, by have := (ownerRole s i).isLt; omega⟩

theorem all_owner (b : Fin 32) (s : Fin 2) (i : Fin 9) :
    owner (firstRole b (realizedOwnerRole s i)) = slab b s := by
  have h : ∀ b s i, owner (firstRole b (realizedOwnerRole s i)) = slab b s := by decide +kernel
  exact h b s i

theorem all_star (b : Fin 32) (s : Fin 2) (i : Fin 4) :
    owner (firstRole b (centerRole s)) = owner (firstRole b (leafRole s i)) ∧
    (firstRole b (centerRole s)).val < (firstRole b (leafRole s i)).val := by
  have h : ∀ b s i,
      owner (firstRole b (centerRole s)) = owner (firstRole b (leafRole s i)) ∧
      (firstRole b (centerRole s)).val < (firstRole b (leafRole s i)).val := by decide +kernel
  exact h b s i

theorem all_shared (b : Fin 32) :
    owner (firstRole b 23) = owner (firstRole b 24) ∧
    (firstRole b 23).val < (firstRole b 24).val := by
  have h : ∀ b, owner (firstRole b 23) = owner (firstRole b 24) ∧
    (firstRole b 23).val < (firstRole b 24).val := by decide +kernel
  exact h b

def ordRoleCase (s : Fin 2) (j : Fin 607) : Prop :=
  let l := (ordinaryRead s j).1
  let r := (ordinaryRead s j).2.1
  l=r ∨ (∃ i : Fin 4, l=(centerRole s).val ∧ r=(leafRole s i).val) ∨
        (∃ i : Fin 4, r=(centerRole s).val ∧ l=(leafRole s i).val)

instance (s : Fin 2) (i : Fin 607) : Decidable (ordRoleCase s i) := by
  unfold ordRoleCase
  infer_instance

theorem read_ordRoleCase (s : Fin 2) (i : Fin 607) : ordRoleCase s i := by
  have h : ∀ s i, ordRoleCase s i := by decide +kernel
  exact h s i

#print axioms relabel_first
#print axioms all_owner
#print axioms all_star
#print axioms all_shared
#print axioms read_ordRoleCase
end
end RectangularH3.External.G29.FullPairRoles
