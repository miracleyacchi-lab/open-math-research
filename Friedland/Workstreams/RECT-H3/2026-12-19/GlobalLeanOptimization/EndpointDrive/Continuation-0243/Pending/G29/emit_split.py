from pathlib import Path
import hashlib,os
D=Path(__file__).resolve().parent
orig=D/'G29Temporal32At8_01L.lean'
assert hashlib.sha256(orig.read_bytes()).hexdigest()=='7f784eeb62db2d9e414d56ff4b1daff7f17727c05912bbdd07b42271efa091bc'
S=D/'row-split'; S.mkdir(exist_ok=True)
src=orig.read_text()
base=src[:src.index('theorem checked_rows')]+'''def checkPackedRowRange (lo len : ℕ) : Bool :=
  (List.range len).all fun k => rowOK (lo+k)

theorem rowOK_of_range (lo len : ℕ) (hr : checkPackedRowRange lo len = true)
    (i : ℕ) (hl : lo ≤ i) (hh : i < lo+len) : rowOK i = true := by
  have h : i-lo < len := by omega
  change (List.range len).all (fun k => rowOK (lo+k)) = true at hr
  have hd := List.all_eq_true.mp hr (i-lo) (List.mem_range.mpr h)
  change rowOK (lo+(i-lo)) = true at hd
  simpa only [Nat.add_sub_of_le hl] using hd
#print axioms checked_observer
end RectangularH3.Krylov.G29Temporal32At8_01L
'''
baseName='G29Temporal32At8_01LData'
def write(name,content):
 p=S/(name+'.lean')
 if not p.exists():p.write_text(content)
 else: assert p.read_text()==content
write(baseName,base)
mods=[baseName]
tests=[]
for lo in range(0,1041,64):
 hi=min(1041,lo+64)
 m='G29Temporal32At8_01LRows'+str(lo); mods.append(m); tests.append((lo,hi))
 write(m,f'''import {baseName}
namespace RectangularH3.Krylov.G29Temporal32At8_01L
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000
theorem checkedPackedRows{lo} : checkPackedRowRange {lo} {hi-lo}=true := by decide +kernel
#print axioms checkedPackedRows{lo}
end RectangularH3.Krylov.G29Temporal32At8_01L
''')
assembly=''.join('import '+m+'\n' for m in mods[1:])+'''namespace RectangularH3.Krylov.G29Temporal32At8_01L
theorem checked_rows : (List.range n).all rowOK=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.mem_range.mp hi
  change i < 1041 at h
'''
for lo,hi in tests[:-1]:
 assembly+=f'  by_cases h{lo} : i < {hi}\n  · exact rowOK_of_range {lo} {hi-lo} checkedPackedRows{lo} i (by omega) h{lo}\n'
lo,hi=tests[-1]
assembly+=f'''  exact rowOK_of_range {lo} {hi-lo} checkedPackedRows{lo} i (by omega) h
#print axioms checked_rows
end RectangularH3.Krylov.G29Temporal32At8_01L
'''
write('G29Temporal32At8_01L',assembly)
runner=(D/'run.sh').read_text().split('\nsource_root=')[0]
# only original compiled facts reconstructed; fresh physical inference checked independently
runner+='\nsource_root="$s/left32"\n(cd "$source_root"; sha256sum -c PINNED_ARCHIVE_SHA256)\n'
runner+='for m in '+' '.join(mods+['G29Temporal32At8_01L'])+'; do\n  run "$m" "$source_root/row-split" restore-only\ndone\n'
runner+='run G29Temporal01LBoundary40 "$source_root" restore-only\n'
runner+='run G29Temporal01LActual32At8Core "$source_root" strict-independent\n'
runner+='run G29Temporal01LActual40Joined "$source_root" strict-independent\n'
(D/'run-row-split.sh').write_text(runner)
