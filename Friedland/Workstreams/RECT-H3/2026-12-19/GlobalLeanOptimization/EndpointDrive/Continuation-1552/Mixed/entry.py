from pathlib import Path
d=Path(__file__).resolve().parent
src=d.parent.parent/'h3-publish-1522'/'Mixed'/'BandMixedFoldedEntry1522.lean'
import sys
for i,j,lo,hi in [tuple(map(int,sys.argv[1:]))] if len(sys.argv)>1 else [(1,2,0,2),(0,1,2,12)]:
 n=f'BandFolded{i}To{j}Mark{lo}To{hi}1552'
 s=src.read_text().replace('import BandMixedFoldedData1522','import '+n)
 s=s.replace('open Gale Matrix',f'open Gale Matrix R{i}T{lo}').replace('band_first_left_inverse_two_marks1522',f'band_inverse_row{i}_marks{lo}to{hi}_1552')
 s=s.replace('(b : Fin 2)',f'(r : Fin {j-i}) (b : Fin {hi-lo})')
 s=s.replace('Fin.castLE (by decide : 2≤12) b',f'⟨{lo}+b.val, by omega⟩')
 for n2 in ['aCast','coordinate','vCast','target','leftRow','aNat','vWeight','folded_matches_target1522']:
  s=s.replace(n2,f'R{i}T{lo}.{n2}')
 for n2 in ['leftRow','aNat','vWeight','folded_matches_target1522','vCast']:
  s=s.replace(f'R{i}T{lo}.{n2} ',f'R{i}T{lo}.{n2} r ')
 s=s.replace(f'folded_matches_R{i}T{lo}.target1522 b k',f'R{i}T{lo}.folded_matches_target1522 r b k').replace(f'R{i}T{lo}.vCast r d',f'(R{i}T{lo}.vCast r) d')
 s=s.replace('t=0 ∧ k=0',f'10*t.val+k.val = {i}+r.val')
 (d/f'{n}Entry.lean').write_text(s)
