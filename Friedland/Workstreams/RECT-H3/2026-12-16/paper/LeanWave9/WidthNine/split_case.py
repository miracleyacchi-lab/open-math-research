"""Deterministic compressed-certificate checkpoints for square first axes 9,9."""
import re, sys
from pathlib import Path
from quotient_render import generate

def work(c):
    a=b=9; r=(81*c+16+c-1)//(16+c); e=81-r
    prefix='Tail9' if c==56 else f'Tail9C{c}'
    nm=f'Q9_9_{c}'
    generate(9,9,c,reduced=True)
    p=Path(f'RedGF2Data9_9_{c}.lean')
    s=p.read_text()
    base=s[:s.index(f'theorem {nm}_parts')]
    base=base.replace('import ReducedRows','import ReducedRows\nimport ReducedPartsRows')
    Path(f'{prefix}Base.lean').write_text(base+f'#print axioms {nm}_old\nend RectangularH3.QuotientBinary\n')
    rows=re.findall(rf'^private theorem {nm}_row(\d+) : (.*) := by rfl$',s,re.M)
    assert len(rows)==e
    chunk_count=(e+2)//3
    for i in range(chunk_count):
        t=f'import {prefix}Base\nnamespace RectangularH3.QuotientBinary\nset_option exponentiation.threshold 8192\nset_option maxRecDepth 16384\nset_option maxHeartbeats 96000000\n'
        for q,rhs in rows[3*i:3*i+3]:
            t+=f'theorem {nm}_p{q} : checkPartsRow {nm}_red 9 9 {r} {q} = true := by rfl\n'
            t+=f'theorem {nm}_r{q} : {rhs} := by rfl\n'
            t+=f'#print axioms {nm}_p{q}\n#print axioms {nm}_r{q}\n'
        Path(f'{prefix}Chunk{i}.lean').write_text(t+'end RectangularH3.QuotientBinary\n')
    common=f'(D := {nm}_red) (a := 9) (b := 9)'
    def folded(pref, accessor, args):
        body=f'({pref}Zero {args})'
        for q in range(e):
            body=f'({pref}Step {args} (n := {q}) {body} {nm}_{accessor}{q})'
        return body
    part=common+f' (r := {r})'
    proj=common+f' (c := {c}) (r := {r})'
    end=''.join(f'import {prefix}Chunk{i}\n' for i in range(chunk_count))+'namespace RectangularH3.QuotientBinary\nset_option maxHeartbeats 10000000\nset_option maxRecDepth 16384\n'
    end+=f'theorem {nm}_parts : checkParts {nm}_red 9 9 {e} {r} = true :=\n  assembleParts {part} {folded("partsRow","p",part)}\n'
    end+=f'theorem {nm}_proj : checkReduced {nm}_red 9 9 {c} {e} {r} = true :=\n  assembleReduced {proj} {folded("reducedRow","r",proj)}\n'
    end+=f'#print axioms {nm}_parts\n#print axioms {nm}_proj\nend RectangularH3.QuotientBinary\n'
    Path(f'{prefix}Assemble.lean').write_text(end)
    Path('draft_monolithic').mkdir(exist_ok=True)
    p.rename(Path('draft_monolithic')/p.name)
if __name__=='__main__':
    work(int(sys.argv[1]))
