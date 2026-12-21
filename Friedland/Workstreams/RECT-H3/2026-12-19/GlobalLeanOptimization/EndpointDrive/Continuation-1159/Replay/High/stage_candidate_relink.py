"""Generate an isolated combined relink candidate. No build, ref update,
or replacement of old files/objects. Verify every generated module before
using any final theorem; generated source is not an acceptance receipt.
"""
from hashlib import sha256
from pathlib import Path
import re, sys

base=Path(sys.argv[1]).resolve()
plan=Path(sys.argv[2]).read_text().split('high relink order; exact selected source paths as resolved\n')[1]
out=Path(sys.argv[3]).resolve()
out.mkdir(parents=True, exist_ok=True)
affected=dict(line.split('\t',1) for line in plan.splitlines() if '\t' in line)
leaves={
 'SharedSpineSchubertEliminate':'SharedSpineSchubertEliminateLight1159',
 'SharedSpineFixedPEigenbasis':'SharedSpineFixedPEigenbasisLight1159',
 'SharedSpineFixedPSpectrum':'SharedSpineFixedPSpectrumLight1159',
}
symbols={
 'polynomial_image_proper_of_card_lt':'polynomial_image_proper_of_card_lt_monomial_count',
 'finite_polynomial_images_proper':'finite_polynomial_images_proper_monomial_count',
 'fixedP_simple_shift_eigenbasis':'fixedP_simple_shift_eigenbasis_light1159',
 'matrixSpectrumGuard':'matrixSpectrumGuardLight1159',
 'matrixSpectrumGuard_eval':'matrixSpectrumGuardLight_eval1159',
 'matrixSpectrumGuard_ne_zero_iff':'matrixSpectrumGuardLight_ne_zero_iff1159',
 'fixedP_simultaneous_simple_spectrum':'fixedP_simultaneous_simple_spectrum_light1159',
}
dst={m:leaves.get(m,m+'Relink1159') for m in affected}
receipts=[]
for m,src in affected.items():
    if m in leaves: continue # import the real replacement module, not a wrapper
    fp=base/src
    before=fp.read_bytes()
    s=before.decode()
    s=re.sub(r'^((?:public\s+|private\s+|meta\s+)*import(?:\s+all)?\s+)([\w.]+)',
             lambda x:x[1]+dst.get(x[2],x[2]),s,flags=re.M)
    s=re.sub(r'\b('+'|'.join(symbols)+r')\b',lambda x:symbols[x[0]],s)
    if m == 'SharedSpineFixedPAdmissibleCenter':
        s=s.replace('theorem fixedP_guard_of_literal_injective',
                    'omit [CharZero K] in\ntheorem fixedP_guard_of_literal_injective')
    new=out/(dst[m]+'.lean')
    new.write_text(s)
    receipts.append('\t'.join((m,dst[m],src,sha256(before).hexdigest(),sha256(new.read_bytes()).hexdigest())))
(out/'RELINK-INPUTS.tsv').write_text('old_module\tnew_module\toriginal_source\tbefore_sha256\tafter_sha256\n'+'\n'.join(receipts)+'\n')
(root:=out/'OfficialHighAfterD7Relink1159.lean').write_text('''import OfficialAfterA17FifthD9AndD71104
import Case3aValidMinimum0925Relink1159

namespace RectangularH3.Backwards107

theorem official_high_after_d7_relink_1159 :
    H3Exact ↔ Ends (afterHit scopeAfterA17FifthD9AndD71104 sharedSpineCase3aHighHit0848) :=
  official_after_a17_fifth_d9_and_d7_1104.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_case3a_high_split_minimum_0925)).trans all_iff_ends)

#print axioms official_high_after_d7_relink_1159
end RectangularH3.Backwards107
''')
print(len(receipts),'relinked candidates, in order in RELINK-INPUTS.tsv; no verified objects written')
