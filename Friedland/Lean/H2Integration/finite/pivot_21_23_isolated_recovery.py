#!/usr/bin/env python3
"""Optional recovery for exactly one unaccepted 21_23 module.
Not wired into the live workflow; use only after the exact retry fails.
No proof terms are altered. Each original declaration receives its own
module import boundary while the final module keeps its old name.
"""
from pathlib import Path
import hashlib
import re
import runpy
import sys

CASE='21_23'
TARGET='SeedGroup1Part2_2'
TARGET_SHA='f6bae73f660adfcd011401b356da2d9911382411791082d66c8b82871d4fa845'
DRIVER_SHA='73a169b02b5000158de93748a587dafa4166715be1b5e1543169d0798981592c'
FOOTER='end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close21_23\nend\n'
DECL=re.compile(r'(?m)^(?:theorem|def) ([A-Za-z_][A-Za-z_0-9\']*)\b')
EXPECTED=('labels','matchPivotRow','matchPivotFrom0Len3','matchPivotFrom3Len2',
          'matchPivotFrom5Len2','matchPivotFrom3Len4','matchPivotFrom0Len7','matchPivotFrom7Len3')
def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()

def refine_isolated(files,chunks,case):
    if case!=CASE: return files,chunks
    raw=files[TARGET]
    assert sha(raw)==TARGET_SHA, 'unrecognized target proof source'
    starts=list(DECL.finditer(raw))
    assert tuple(m.group(1) for m in starts)==EXPECTED
    head=raw[:starts[0].start()]
    assert raw.endswith(FOOTER)
    imports,section=head.split('\nsection\n',1)
    assert all(not x or x.startswith('import ') for x in imports.splitlines())
    assert all(not x or x.startswith(('namespace ','open ','set_option ')) for x in section.splitlines())
    end=len(raw)-len(FOOTER)
    pieces=[raw[m.start():starts[i+1].start() if i+1<len(starts) else end] for i,m in enumerate(starts)]
    assert head+''.join(pieces)+FOOTER==raw
    out={};names=[]
    for n,v in files.items():
        if n!=TARGET:
            assert n not in out
            out[n]=v
            continue
        for i,part in enumerate(pieces):
            name=TARGET if i==len(pieces)-1 else f'{TARGET}Isolated{i}'
            assert name not in out and (name==TARGET or name not in files)
            prior=('import '+names[-1]+'\n') if names else ''
            out[name]=imports.rstrip('\n')+'\n'+prior+'\nsection\n'+section+part+FOOTER
            names.append(name)
    assert all(out[n]==v for n,v in files.items() if n!=TARGET)
    return out,{'original_chunks':chunks,'isolated_recovery':{'target':TARGET,'target_sha256':TARGET_SHA,
        'names':names,'declarations':list(EXPECTED),'proof_body_changes':0}}

def main():
    here=Path(__file__).resolve().parent
    b=(here/'split_recovery_driver.py').read_bytes()
    assert hashlib.sha256(b).hexdigest()==DRIVER_SHA
    s=b.decode()
    anchors={
        'from split_seed_modules import split_group':'from split_seed_modules import split_group\\nfrom pivot_21_23_isolated_recovery import refine_isolated',
        '            files,chunks=split_group(name,g.read_text(),k)':'            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_isolated(files,chunks,k)'
    }
    for a,b in anchors.items():
        assert s.count(a)==1, a
        s=s.replace(a,b)
    dst=here/'_generated_pivot_21_23_driver.py'
    compile(s,str(dst),'exec')
    assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst)
        runpy.run_path(str(dst),run_name='__main__')
    finally:
        dst.unlink(missing_ok=True)
if __name__=='__main__':
    assert __debug__
    main()
