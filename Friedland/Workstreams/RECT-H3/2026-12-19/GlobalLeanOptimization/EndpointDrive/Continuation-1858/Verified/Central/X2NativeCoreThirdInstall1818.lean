import X2ActualBasicZInstall0245

namespace RectangularH3.X2
open LinearMap

variable {K G I₀ J₀ I J : Type*} [Field K] [DecidableEq G]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
local notation "F" => Site0203 B Q T

/-- Supply the original third-factor table for a local H₀ rank witness.
Unlike the post-Hall basic install, this is allowed to set *all* core
third labels of i/j when they are off the two fixed receiver banks.
The y table, slopes, velocities and both original pivot maps are retained;
only the new rank witness is chosen, not a replacement of existing z. -/
theorem native_core_third_install1818
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (h : NativePivotGuard0203 A g p SY SZ) (z : ∀ u,F u→J→K) :
    let A' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
      { A with donor := fun u => { A.donor u with z := fun l =>
          if (u = g ∨ u = p) then ((A.donor u).z l) else (SZ.symm (0,z u l)) } }
    ∃ h' : NativePivotGuard0203 A' g p SY SZ,
      nativeYMarked0203 A' g = nativeYMarked0203 A g ∧
      nativeZUsed0203 A' g p = nativeZUsed0203 A g p ∧
      ∀ u, u≠g → u≠p → ∀ l, ((normalizedPhysicalRow0203 A' g p SY SZ h').donor u).z l = z u l := by
  intro A'
  have he (u : G) (hu : u = g ∨ u = p) :
      (A'.donor u).z = (A.donor u).z := by
    funext l
    change (if (u = g ∨ u = p) then ((A.donor u).z l) else (SZ.symm (0,z u l))) = _
    rw [if_pos hu]
  have hZ : nativeZUsed0203 A' g p = nativeZUsed0203 A g p := by
    unfold nativeZUsed0203
    rw [he g (Or.inl rfl), he p (Or.inr rfl)]
  let h' : NativePivotGuard0203 A' g p SY SZ :=
    ⟨h.yTop,hZ.symm ▸ h.zTop,h.slopeDistinct,h.anchorOffBasic,h.anchorOffStar⟩
  refine ⟨h',rfl,hZ,?_⟩
  intro u hg hp l
  have hz : (A'.donor u).z l = SZ.symm (0,z u l) := by
    change (if (u = g ∨ u = p) then ((A.donor u).z l) else (SZ.symm (0,z u l))) = _
    rw [if_neg (fun h => h.elim hg hp)]
  change actualNormalizedQuot0203 SZ (nativeZUsed0203 A' g p) h'.zTop ((A'.donor u).z l) = _
  rw [hz]
  unfold actualNormalizedQuot0203
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,SZ.apply_symm_apply]
  simp

#print axioms native_core_third_install1818
end RectangularH3.X2
