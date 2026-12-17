from pathlib import Path
import re,sys
begin,end=map(int,sys.argv[1:3])
assert (begin,end)==(19,end) and 19<=end<=26
num=[f'{k:03}' for k in range(begin,end+1)]
p=Path(__file__).resolve().parent
tsv=[tuple(map(int,row.split())) for row in (p/'masks.tsv').read_text().splitlines()]
def parse(k, suff=''):
    f=p/'checks'/f'ThirdPointwiseMaskChunk{k:03}{suff}.lean'
    xs=[tuple(map(int,x)) for x in re.findall(r'⟨(\d+),(\d+),(\d+)⟩',f.read_text())]
    assert xs==tsv[32*k:32*(k+1)]
    return xs
old=sum((parse(k,'Rfl' if k==18 else '') for k in (*range(19),249)),[])
new=sum((parse(k) for k in range(begin,end+1)),[])
key=lambda xs:{(a,b,a+b+1) for a,b,_ in xs}
A,B=key(old),key(new)
assert len(A)==len(old)==635 and len(B)==len(new) and not A&B
print(f'prior={len(A)} added={len(B)} overlap={len(A&B)} total={len(A|B)} remaining={len(tsv)-len(A|B)}')
imp='import ThirdPointwiseGrid103\n'+''.join(f'import checks.ThirdPointwiseMaskChunk{i}\n' for i in num)
ls=' ++ '.join(f'batch{i}' for i in num)
lemmas=','.join(f'batch{i}_checked' for i in num)
(p/'ThirdPointwiseVerifiedIncrement106.lean').write_text(imp+f"""
namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def checkedIncrement106 : List Cert := {ls}

theorem checked_increment_masks106 : checkedIncrement106.all check = true := by
  simp only [checkedIncrement106,List.all_append,{lemmas},Bool.and_self]

theorem checked_increment_size106 : checkedIncrement106.length = {len(B)} := by decide

theorem grid_of_checked_increment106 {{u : Cert}} (hu : u ∈ checkedIncrement106) :
    GridSpan u.a u.b (c u) (expected u.a u.b (c u)) :=
  grid_of_pointwise_mask103 (chunkSound checked_increment_masks106 hu)

#print axioms checked_increment_size106
#print axioms grid_of_checked_increment106
end RectangularH3.ThirdGap.Pointwise
""")
