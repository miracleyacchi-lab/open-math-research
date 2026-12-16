"""Build a small Lean dispatch using only complete checked GF(2) witnesses."""
from pathlib import Path
import argparse,re
ap=argparse.ArgumentParser()
ap.add_argument("cert_directory",type=Path)
ap.add_argument("first_axis_nine_lean_file",type=Path)
args=ap.parse_args()
root=args.cert_directory
marks=[]
for f in sorted(root.glob('ShortSeed9_*FinalCached.olean'), key=lambda f: tuple(map(int,re.findall(r'\d+',f.stem)))):
 m=re.fullmatch(r'ShortSeed9_(\d+)_(\d+)FinalCached',f.stem)
 b,c=map(int,m.groups())
 log=root/'logs'/(f.stem+'.log')
 if not log.exists():continue
 text=log.read_text()
 if 'sorryAx' in text or 'error:' in text or f"seed_9_{b}_{c}' depends on axioms" not in text:continue
 marks.append((b,c-b,f.stem))
assert marks
z=args.first_axis_nine_lean_file.read_text().split('private theorem')[0]
old=[tuple(map(int,k)) for k in re.findall(r'\((\d+),(\d+)\)',z)][4:]
solved={(b,u) for b,u,_ in marks}
assert solved<=set(old)
miss=[x for x in old if x not in solved]
bw=min(v for v,_ in miss)-1
name='Wave16NineLayer'
lines=['import Wave16ShortBands']+['import '+m for _,_,m in marks]+[
 '', 'namespace RectangularH3.SubmissionWave16', 'open SubmissionWave15', '',
 'def checked9 : List (ℕ × ℕ) := ['+','.join(f'({b},{u})' for b,u,_ in marks)+']',
 'def outstanding9 : List (ℕ × ℕ) := (residual9.drop 4).filter (fun j => decide (j∉checked9))',
 '',
 'theorem checked9_grid : SeedList 9 checked9 := by',
 '  intro b u h',
 '  simp only [checked9,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h',
 '  rcases h with '+'|'.join('⟨rfl,rfl⟩' for _ in marks)]
lines += [f'  · exact QuotientBinary.seed_9_{b}_{b+u}' for b,u,_ in marks]
lines += [
 '',
 'theorem nine_seed_fill (hs : SeedList 9 outstanding9) : SeedList 9 (residual9.drop 4) := by',
 '  intro b u h',
 '  by_cases hk : (b,u)∈checked9',
 '  · exact checked9_grid b u hk',
 '  · exact hs b u (List.mem_filter.mpr ⟨h,by simpa only [decide_eq_true_eq] using hk⟩)',
 '',
 'theorem short9_from_outstanding {b c : ℕ} (hS : Strict 9 b c) (hc : c≤L 9 b)',
 '    (h : SeedList 9 outstanding9) : GridSpan 9 b c (expected 9 b c) :=',
 '  short9_noBase hS hc (fun v _ _ hm => nine_seed_fill h v _ hm)',
 '',
 f'theorem short9_through_{bw} {{b c : ℕ}} (hS : Strict 9 b c) (hb : b≤{bw}) (hc : c≤L 9 b) :',
 '    GridSpan 9 b c (expected 9 b c) := by',
 '  apply short9_noBase hS hc',
 '  intro v hv _ hm',
 '  by_cases hk : (v,c-b)∈checked9',
 '  · exact checked9_grid v _ hk',
 '  have hmem : (v,c-b)∈outstanding9 := List.mem_filter.mpr ⟨hm,by simpa only [decide_eq_true_eq] using hk⟩',
 f'  have hAll : outstanding9.all (fun j => decide ({bw}<j.1))=true := by decide +kernel',
 '  have hlt := of_decide_eq_true (List.all_eq_true.mp hAll _ hmem)',
 '  omega',
 '',
 f'theorem outstanding9_count : outstanding9.length={len(miss)} := by decide +kernel',
 '#print axioms checked9_grid',
 '#print axioms short9_from_outstanding',
 f'#print axioms short9_through_{bw}',
 '#print axioms outstanding9_count',
 'end RectangularH3.SubmissionWave16','']
Path(name+'.lean').write_text('\n'.join(lines))
print('checked',len(marks),'outstanding',len(miss),'short width through',bw)
