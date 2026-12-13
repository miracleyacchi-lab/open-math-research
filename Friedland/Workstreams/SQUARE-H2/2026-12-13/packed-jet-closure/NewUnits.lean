import PackA
import PackB
import PackC
import Rest
namespace ResearchVerification.Friedland.SquareH2
open Matrix RestrictedDirectJet SatelliteJetTemplates
open _root_.Friedland.Word

theorem verified_unit {h t j e f p : ℕ} (d : Data h t j e f p)
    (sel : Fin (n h j e) → Orig h t j e f p) (steps : List Step)
    (hc : run (n h j e) (encoded d sel) steps [] 0=true) :
    IsUnit ((directMinor d sel).map (Int.castRingHom ℂ)) := by
  let : Fact (Nat.Prime 8191) := ⟨_root_.Friedland.Word.prime⟩
  let M := (directMinor d sel).transpose
  have hu : IsUnit (M.map (Int.castRingHom K)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (M.map (Int.castRingHom K)).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    ext v
    simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
    exact ⟨trivial_kernel d sel steps hc v,fun h => by rw [h,Matrix.mulVec_zero]⟩
  have hdet : (M.map (Int.castRingHom K)).det≠0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hA : (directMinor d sel).det≠0 := by
    intro he
    apply hdet
    unfold M
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,Matrix.det_transpose,he,map_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  change ((directMinor d sel).det:ℂ)≠0
  exact_mod_cast hA

theorem all_units : RestrictedProviderBridge.UnitObligations :=
  ⟨AllJetUnits.unit0,AllJetUnits.unit1,
   verified_unit data2 sel2 steps2 checked2,verified_unit data3 sel3 steps3 checked3,
   AllJetUnits.unit4,verified_unit data5 sel5 steps5 checked5,
   verified_unit data6 sel6 steps6 checked6,verified_unit data7 sel7 steps7 checked7,
   AllJetUnits.unit8,verified_unit data9 sel9 steps9 checked9,
   verified_unit data10 sel10 steps10 checked10,verified_unit data11 sel11 steps11 checked11⟩

theorem geometry : RestrictedHead.RestrictedOvermark :=
  RestrictedLayout.normalized_of_raw (RestrictedProviderBridge.raw_of_units all_units)

theorem exact_of_107 (L : ExactAssembly.LiteralInputs) : H2AnchorEquivalence.H2Exact :=
  ExactAssembly.exact_of_geometry geometry L

theorem exact_of_eliminations (L : DiagonalStack.Frozen.Remaining) :
    H2AnchorEquivalence.H2Exact :=
  DiagonalStack.exact_of_units (DiagonalStack.Frozen.entries L) all_units

end ResearchVerification.Friedland.SquareH2
