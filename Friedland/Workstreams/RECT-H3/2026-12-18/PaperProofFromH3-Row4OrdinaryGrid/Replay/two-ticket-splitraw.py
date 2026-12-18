from pathlib import Path
import json
p=Path('Seat36Raw188.lean')
s=p.read_text()
A=json.loads(Path('Seat36Normalized188.json').read_text())['rawRows']
assert len(A)==178
start=s.index('private def digitsRaw0') if 'private def digitsRaw0' in s else s.index('def digitsRaw')
end=s.index('def localRow')
arr=lambda B:'#[\n'+',\n'.join('  #['+','.join(map(str,r))+']' for r in B)+'\n]'
defs='\n'.join(f'private def digitsRaw{k} : Digits := {arr(A[16*k:16*(k+1)])}\n' for k in range(12))
defs+='\nprivate def rawDigit (i j : Nat) : Nat :=\n  match i / 16 with\n'
defs+=''.join(f'  | {k} => digit digitsRaw{k} (i % 16) j\n' for k in range(12))
defs+='  | _ => 0\n\n'
s=s[:start]+defs+s[end:]
s=s.replace('digit digitsRaw k j','rawDigit k j')
p.write_text(s)
