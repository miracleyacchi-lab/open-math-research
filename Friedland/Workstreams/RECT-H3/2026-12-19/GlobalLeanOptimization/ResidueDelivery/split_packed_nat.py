"""Preserve a tiny compact table with bounded Lean module memory."""
from pathlib import Path
import re,sys
p=Path(sys.argv[1]); f=(p/'CenteredPackedNatTable.lean').read_text()
base,rest=f.split('def data00',1)
base+='end RectangularH3.Centered.PackedNatCatalogue\n'
(p/'CenteredPackedNatBase.lean').write_text(base)
body,tail=('def data00'+rest).split('\ndef catalogueParts',1)
rows=list(re.finditer(r'def data(\d+) :=[^\n]*\ntheorem ok\1 :[^\n]*\n',body))
tags=[]
for j in range(0,len(rows),4):
    sub=rows[j:j+4]; tag=f'{j//4:02}'; tags.append(tag)
    keys=[r[1] for r in sub]
    lines=''.join(r[0] for r in sub)
    vals=[re.search(r'good data\d+ (\d+) (\d+)',r[0]).groups() for r in sub]
    members=[f'(data{k},{n},{w})' for k,(n,w) in zip(keys,vals)]
    s=f'''import CenteredPackedNatBase
namespace RectangularH3.Centered.PackedNatCatalogue
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
{lines}
def part{tag} : List (Option (List IntervalReceipt) × Nat × Nat) := [{', '.join(members)}]
theorem partOk{tag} : part{tag}.all (fun p => good p.1 p.2.1 p.2.2) = true := by
  simp only [part{tag}, List.all_cons, List.all_nil, {', '.join('ok'+k for k in keys)}, Bool.and_self]
end RectangularH3.Centered.PackedNatCatalogue
'''
    (p/f'CenteredPackedNatPart{tag}.lean').write_text(s)
s=''.join(f'import CenteredPackedNatPart{tag}\n' for tag in tags)
s+='namespace RectangularH3.Centered.PackedNatCatalogue\n'
s+='def catalogueParts : List (Option (List IntervalReceipt) × Nat × Nat) := '+ ' ++ '.join('part'+tag for tag in tags)+'\n'
s+='theorem parts_good : catalogueParts.all (fun p => good p.1 p.2.1 p.2.2) = true := by\n'
s+='  simp only [catalogueParts, List.all_append, '+', '.join('partOk'+tag for tag in tags)+', Bool.and_self]\n'
s+='\ntheorem member_mass'+tail.split('\ntheorem member_mass',1)[1]
(p/'CenteredPackedNatFinal.lean').write_text(s)
print('CenteredReceiptNatCodec CenteredPackedNatBase '+' '.join('CenteredPackedNatPart'+tag for tag in tags)+' CenteredPackedNatFinal')
