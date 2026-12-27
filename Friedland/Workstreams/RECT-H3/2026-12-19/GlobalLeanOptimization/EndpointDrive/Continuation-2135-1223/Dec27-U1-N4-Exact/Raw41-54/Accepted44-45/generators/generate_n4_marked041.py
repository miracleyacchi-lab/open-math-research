from pathlib import Path
import numpy as np
p=Path(__file__).resolve().parent
a=np.load(p/'N4-prime1009-41-54-sharp-channel-band3.npz')
s="""import U1OriginalGaleBankHasNoRawInfinityWitnessExceptTheTrueKernelOfTheExplicitMarkedPhysicalRowMapDec27
import Mathlib.Tactic.NormNum.Prime
namespace RectangularH3.Backwards107.YearEnd.N4Original041Dec27
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
"""
for name in ['x','y','G']:
 words=[sum(int(v)<<(10*j) for j,v in enumerate(row)) for row in a[name]]
 s+='def '+name+'Words : Array Nat := #['+',\n'.join(map(str,words))+']\n'
s+="""
def rd10 (w:Array Nat)(i j:ℕ): ℤ := ((w[i]! >>> (10*j))%1024:ℕ)
def x (i:Fin 133)(j:Fin 16):ℤ:=rd10 xWords i j
def y (i:Fin 133)(j:Fin 16):ℤ:=rd10 yWords i j
def g (z:Fin 41)(i:Fin 54):ℤ:=if i.val<54*z.val/41 then 0 else rd10 GWords z i
def e:Fin 54↪Fin 133:=⟨fun i=>⟨i.val,by omega⟩,fun i j h=>Fin.ext (congrArg (fun t:Fin 133=>t.val) h)⟩
instance : Fact (Nat.Prime 1009) :=⟨by norm_num⟩
abbrev F:=ZMod 1009
def xx(i:Fin 133)(j:Fin 16):F:=(x i j:F)
def yy(i:Fin 133)(j:Fin 16):F:=(y i j:F)
def gg(z:Fin 41)(i:Fin 54):F:=(g z i:F)
abbrev W := ∀i,both xx yy (e i)
def M : W→ₗ[F](Fin 41→full xx yy) :=
 LinearMap.pi (fun z=>trueOriginalPhysicalGaleRowAtEachFixedIndex e xx yy (gg z))
theorem the_recorded_original_supported_041_selector_has_both_true_floor_supports :
 M2FloorSupport2135 41 0 54 g:=by
 intro z i;constructor
 · simp
 · intro _ hi
   have lo:i.val<54*z.val/41:=by simpa only [Nat.mul_zero,zero_add] using hi
   simp[g,lo]
theorem the_original_marked_041_joint_kernel_alone_suffices_for_the_historical_gate_and_critical_grid_dec27
 (h:Function.Injective M):
 effectiveFloorRawPeriodHit560185 16 16 32 ∧ GridSpan 16 16 32 133:=by
 have H:RawFieldDirect2135 e gg xx yy:=
   (original_marked_raw_Gale_is_iff_joint_injectivity_on_the_original_polar_spaces_dec27 e gg xx yy).mpr h
 have hit:effectiveFloorRawPeriodHit560185 16 16 32:=by
   unfold effectiveFloorRawPeriodHit560185
   rw[show expected 16 16 32=133 by decide]
   exact ⟨41,0,54,1009,by decide,(inferInstance : Fact (Nat.Prime 1009)).out,by decide,by decide,e,g,x,y,
     the_recorded_original_supported_041_selector_has_both_true_floor_supports,H⟩
 exact ⟨hit,valid_effective_floor_raw_period560185 (a:=16) (b:=16) (c:=32) (by constructor <;> decide) hit⟩
#check @the_original_marked_041_joint_kernel_alone_suffices_for_the_historical_gate_and_critical_grid_dec27
#print axioms the_original_marked_041_joint_kernel_alone_suffices_for_the_historical_gate_and_critical_grid_dec27
end
end RectangularH3.Backwards107.YearEnd.N4Original041Dec27
"""
(p/'work/U1PhysicalOriginal41By54FullFloorAndRank133OnExplicitMarksToHistoricalHitAndGridDec27.lean').write_text(s)
