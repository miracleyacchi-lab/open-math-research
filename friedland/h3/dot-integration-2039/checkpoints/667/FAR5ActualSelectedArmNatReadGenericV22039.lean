import FAR5OriginalArmNatReadGeneric2039
import FAR5ActualMarkDataV22039
import FAR5PackedActualRowIdentificationV22039

open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
noncomputable section
variable {a b r n0 W0 out L p:Nat} [Fact (Nat.Prime p)]

/-- True pre-projection physical arm matrix at an actual original
active mark, restricted to the chosen original M.2 cells. Pure
literal row/coordinate reads can be checked with minimal imports;
this one symbolic theorem reconnects EVERY owner to the same actual
mark chart, avoiding duplicate geometric proof construction. -/
theorem active_selected_armNat_read2039
    (D:ActualMarkData2039 (a:=a) (b:=b) (r:=r) (n0:=n0) (W0:=W0) (out:=out))
    (owner:Fin n0) (X Y:Nat→Nat)
    (xRead:∀i:Fin a,D.activeX owner i=Int.ofNat (X i.val))
    (yRead:∀j:Fin b,D.activeY owner j=Int.ofNat (Y j.val))
    (sel:Fin L↪Arm a b) (s:Fin L→Nat) (cA cB:Fin W0→Nat)
    (selRead:∀i,(finSumFinEquiv (sel i)).val=s i)
    (aRead:∀j,(D.cells (.inl j)).2.val=cA j)
    (bRead:∀j,(D.cells (.inl j)).1.val=cB j) :
    (armRows (castX (p:=p) D.X) (castY (p:=p) D.Y) (D.active owner)).submatrix
      sel (fun j=>D.cells (.inl j)) =
      natRectMatrix p (originalArmNat2039 p a X Y s cA cB) := by
  ext i j
  let c:=D.cells (.inl j)
  have ha:c.2.val=cA j:=aRead j
  have hb:c.1.val=cB j:=bRead j
  have hr:=selRead i
  change armRows (castX (p:=p) D.X) (castY (p:=p) D.Y)
    (D.active owner) (sel i) c=((originalArmNat2039 p a X Y s cA cB i j:Nat):ZMod p)
  generalize hs:sel i=z
  rw [hs] at hr
  cases z with
  | inl u =>
    have hu:u.val=s i:=hr
    have hl:s i<a:=by rw [←hu];exact u.isLt
    change (if c.2=u then (D.Y (D.active owner) c.1:ZMod p) else 0)=_
    by_cases e:c.2=u
    · have en:cA j=s i:=ha.symm.trans ((congrArg Fin.val e).trans hu)
      rw [if_pos e,D.activeY_read,yRead]
      simp [originalArmNat2039,hl,en,ZMod.natCast_mod,hb]
    · have en:cA j≠s i:=by
        intro he
        apply e
        exact Fin.ext (ha.trans (he.trans hu.symm))
      rw [if_neg e]
      simp [originalArmNat2039,hl,en]
  | inr v =>
    have hv:a+v.val=s i:=hr
    have hl:¬s i<a:=by omega
    have hsub:s i-a=v.val:=by omega
    change (if c.1=v then (D.X (D.active owner) c.2:ZMod p) else 0)=_
    by_cases e:c.1=v
    · have en:cB j=s i-a:=hb.symm.trans ((congrArg Fin.val e).trans hsub.symm)
      rw [if_pos e,D.activeX_read,xRead]
      simp [originalArmNat2039,hl,en,ZMod.natCast_mod,ha]
    · have en:cB j≠s i-a:=by
        intro he
        apply e
        exact Fin.ext (hb.trans (he.trans hsub))
      rw [if_neg e]
      simp [originalArmNat2039,hl,en]

#print axioms active_selected_armNat_read2039
end
end FACombo.R5
