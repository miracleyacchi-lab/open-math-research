from pathlib import Path as P
import shutil,hashlib,tarfile
b=P(__file__).resolve().parent;d=b/'actual-quad-root-custody';d.mkdir(exist_ok=True)
for n in ['objects','sources','evidence','audit','plan']:(d/n).mkdir(exist_ok=True)
m='ActualH3AfterU3BankU5Short500AndFourthQuadraticUpperDec27';o=b/'selected'/(m+'.olean');s=b/'selected'/(m+'.lean');h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
a=b/'logs/actual-quad-root.strict.log';k=b/'logs/actual-quad-root.K.log'
assert o.exists() and 'sorryAx' not in a.read_text() and 'error:' not in a.read_text() and h(o) in k.read_text()
shutil.copyfile(o,d/'objects'/o.name);shutil.copyfile(s,d/'sources'/s.name)
for n in ['actual-quad-root.strict.log','actual-quad-root.K.log']:
 shutil.copyfile(b/'logs'/n,d/'evidence'/n)
ns=['RectangularH3.Backwards107.YearEnd.original_h3_after_true_third_bank_fourth_six_mark_and_quadratic_upper_and_fifth_short500_dec27','RectangularH3.Backwards107.YearEnd.terminal_h3_after_original_third_bank_fourth_six_and_quadratic_upper_and_fifth_short500_dec27']
(d/'audit/Audit.lean').write_text('import '+m+'\n'+'\n'.join('#check @'+n+'\n#print axioms '+n for n in ns)+'\n')
(d/'plan/parents.tsv').write_text('module\tsha256\tarchive_sha256\tlibrary\nActualH3OriginalFirstSecondThirdBankFourthSixMarkAndFifthShort500Dec27\tbe7438e991c9adff62648d482c3fef9b77af14a8f1b0959903c686cbcb0821f5\tsee unified manifest\tsee unified manifest\nU4WholeTrueUpperQuadraticFourthPortDec27\t5fd821bfa185676bfc2bd610ed0a930b93e3d3fe7985b0f031652c14545c62de\td5e4fc575e3826a1f7f29598e70848675eab7d35ff5e413400441a9df6ed8020\tlibfile_fde3_f-bb759d23bc688191bb9d3ff1895e5fdd_d793ecd50af08191a0a41d7e23b43661\nThirdSquare\t3196cfd5ba3940dbb6cf1070dab91d6921a9a020a988170632e332a7f8b69b91\te7fe1a916f640382cd20c87e432aabaa4088411fd0d9f57a9dd55c65a67bd4be\tlibfile_fde3_f-d9f559e2c59c81919681b925a315a076_d793ecd50af08191a0a41d7e23b43661\n')
(d/'RESTORE.txt').write_text('Lean 4.33.1 pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact ordinary source and original parent be7438e991c9adff62648d482c3fef9b77af14a8f1b0959903c686cbcb0821f5, accepted cold after U3 Bank89 and U5 short500. Exactly one existing fourth-input guard refined by excluding actual quadratic upper region a²≤3b and 2L≤c+5 using original unconditional GridSpan, all other seven ports and original rank windows/guards unchanged. No new input closure and no new cut claim without old-nonhit witness. Parent list and upstream archive IDs pinned; restore those verified physical objects and parent upstream path, then run restore.sh in separate dir. Whole input closure still pending central complete16 and non-quadratic domains.\n')
(d/'restore.sh').write_text('''#!/bin/bash
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
: "${H3_ACTUAL_PARENT_PATH:?Set exact be7438 official physical prefix from unified manifest}"
: "${H3_U4_UPPER_PARENT_PATH:?Set two original upper parent object dirs from plan/parents.tsv}"
export LEAN_PATH="$PWD/objects:$H3_U4_UPPER_PARENT_PATH:$H3_ACTUAL_PARENT_PATH"
lean -j1 -M6000 -DwarningAsError=true audit/Audit.lean
leanchecker -v '''+m+'''\n''')
fs=sorted(p for p in d.rglob('*') if p.is_file() and p.name!='SHA256SUMS');(d/'SHA256SUMS').write_text('\n'.join(h(p)+'  '+str(p.relative_to(d)) for p in fs)+'\n')
arc=b/'H3-U4-Actual-H3-After-U3Bank89-U5Lower500-Fourth-Quadratic-Upper-Dec27.tar.xz'
with tarfile.open(arc,'w:xz',preset=3) as t:
 for p in sorted(d.rglob('*')):
  if p.is_file():t.add(p,arcname=str(p.relative_to(d)))
print(arc,arc.stat().st_size,h(arc),len(fs))
