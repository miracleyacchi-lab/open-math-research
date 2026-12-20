"""Produce witnesses for the literal source/target kernels without rechecking cotangent ranks."""
from pathlib import Path
import sys
w=Path(sys.argv[1]); names='sameA diffAA diffABp diffBpA sameBp diffBpBp diffBpC diffCBp sameC diffCC'.split()
consumers=[]
for n in names:
    m='FiveCore_'+n
    suffix='PackedSplit' if n in ('sameBp','diffBpBp') else 'RankZero'
    consumers += [m+'PhysicalBlocks']
    s=f'''import FiveCorePolesRadial
import {m}{suffix}
import {m}ActualRowMaps
'''
    if n=='sameA':
        s += f'import {m}ActualChecks\n'
    s+=f'''
namespace RectH3.Generated.{m}
open RectangularH3.FiveCorePoles
'''
    for side in (['source'] if n=='sameA' else ['source','target']):
        S=side.title()
        s+=f'''
theorem {side}RadialInjectiveC :
    Function.Injective (overC {side}Radial.transpose).mulVec := by
  have hrow : {side}RankRows = id := by decide +kernel
  have h := {side}RankCheck
  rw [hrow] at h
  exact radial_injective_of_mod_cols {side}Radial {side}RankCols {side}RankInv h

theorem actual{S}QuotientExact :
    LinearMap.range (overC {side}Radial.transpose).mulVecLin =
      LinearMap.ker (overC {side}F).mulVecLin :=
  quotient_exact_of_checked_radial {side}Radial {side}F {side}RadialInjectiveC
    (quotient_onto_of_free {side}F {side}Free {side}Det {side}DetCheck {side}FreeCheck)
    {side}Annihilate (by decide)
#print axioms actual{S}QuotientExact
'''
    if n!='sameA': print(m+'ActualRowMaps')
    print(m+'PhysicalBlocks')
    (w/'src'/(m+'PhysicalBlocks.lean')).write_text(s+'\nend RectH3.Generated.'+m+'\n')
