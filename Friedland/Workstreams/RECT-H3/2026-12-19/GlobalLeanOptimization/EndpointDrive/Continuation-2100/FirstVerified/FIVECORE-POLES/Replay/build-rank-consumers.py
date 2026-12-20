from pathlib import Path
import sys
w=Path(sys.argv[1])
for f in sorted((w/'generated').glob('*.lean')):
 m=f.stem
 if m=='Poles_Reserve':continue
 (w/'src'/(m+'RankZero.lean')).write_text(f'''import FiveCorePolesModularRank
import {m}

namespace RectH3.Generated.{m}

theorem cotangentCharZero :
    Function.Injective (cotangentInt.map (Int.castRingHom ℂ)).mulVec := by
  have hcols : cotangentCols = id := by decide +kernel
  have h := cotangentCheck
  rw [←cotangentReadback,hcols] at h
  exact RectangularH3.FiveCorePoles.injective_int_cotangent_of_mod_rows
    cotangentInt cotangentRows cotangentInv h

#print axioms cotangentCharZero

end RectH3.Generated.{m}
''')
