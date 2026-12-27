"""Build the strict original-root FA22 consumer against an explicitly approved, exact, cold-restored parent. No old checkpoint is auto-selected. Output only in a fresh directory."""
import re,hashlib,argparse
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--current-source',type=Path,required=True);a.add_argument('--current-object',type=Path,required=True);a.add_argument('--expected-object',required=True);a.add_argument('--port',required=True);a.add_argument('--old-theorem',required=True);a.add_argument('--out',type=Path);q=a.parse_args()
H=lambda b:hashlib.sha256(b).hexdigest()
root=q.current_source.stem;assert root==q.current_object.stem and q.current_source.suffix=='.lean' and q.current_object.suffix=='.olean';o=H(q.current_object.read_bytes());assert o==q.expected_object
src=q.current_source.read_text()
for name in [root,q.port,q.old_theorem]:assert re.fullmatch('[A-Za-z][A-Za-z_0-9]*',name),name
assert re.search(r'theorem\s+'+q.old_theorem+r'\s*:\s*H3Exact\s*↔\s*'+q.port+r'\s*:=',src)
port_def=re.search(r'\bdef\s+'+q.port+r'\s*:\s*Prop\s*:=\s*(.*?)\s*(?=\n(?:theorem|def|lemma|#|end)\b)',src,flags=re.S);assert port_def
old=port_def.group(1)
start='(GridSpan 22 23 48 267 ∧ BoxExceptActual199'; stop='(a,b,r)≠(22,23,267)))'
assert old.count(start)==1 and old.count(stop)==1 and old.count('BoxExceptActual199')==3
front,seam=old.split(start);mid,tail=seam.split(stop)
assert '13≤a' in mid and 'a≤24' in mid and 'b≤64' in mid and 'r≤1343' in mid and '(13,13,94)' in mid
assert all(v in tail for v in ['25≤a','a≤47','b<4*a','b≤187','r≤8227','b<400*a','b≤18799','r≤827155'])
remaining=front+'BoxExceptActual199'+mid+stop[:-1]+tail
assert old.replace(start,'BoxExceptActual199',1).replace(stop,stop[:-1],1)==remaining
m='OriginalH3OnActualCheckpoint'+o[:10]+'PayingExactlyFiniteA22CriticalPointDec27'
t='original_h3_on_actual_checkpoint_'+o[:10]+'_after_the_unconditional_finite_a22_grid_dec27';newport='ExactRemainingAfterCurrent'+o[:10]+'AndActualFA22ProofDec27'
target='import '+root+'\nimport FASolved28\nnamespace RectangularH3.Backwards107.YearEnd\n\ndef '+newport+' : Prop :=\n '+remaining+'\n\ntheorem '+t+' : H3Exact ↔ '+newport+' := by\n  have old := '+q.old_theorem+"""
  constructor
  · intro h
    obtain ⟨five, ⟨_, A⟩, B, C⟩ := old.mp h
    exact ⟨five, A, B, C⟩
  · rintro ⟨five, A, B, C⟩
    exact old.mpr ⟨five, ⟨_root_.H3FALinear.solved267, A⟩, B, C⟩
#check (_root_.H3FALinear.solved267 : GridSpan 22 23 48 267)
#print axioms _root_.H3FALinear.solved267
#check ("""+t+' : H3Exact ↔ '+newport+')\n#print axioms '+t+'\nend RectangularH3.Backwards107.YearEnd\n'
if q.out is not None:
 q.out.mkdir(exist_ok=False,parents=True)
 with (q.out/(m+'.lean')).open('x')as file:file.write(target)
print('source only, no acceptance:',m,H(target.encode()),'parent:',root,o,'all other input domain text is unchanged')
