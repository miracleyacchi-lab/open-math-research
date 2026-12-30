#!/usr/bin/env python3
"""SOURCE ONLY selected already-corrected but not-yet-verified product
bundle. Original exact data and proof bodies unchanged, no regeneration or
rank. Bundle only two named products with complete type checks; preserve
original namespace FQNs. Parent must approve source bundling."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,re

def h(p):return sha256(Path(p).read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('corrected',type=Path);p.add_argument('ownerSource',type=Path);p.add_argument('fresh',type=Path);p.add_argument('bundleName');p.add_argument('modules',nargs=2);a=p.parse_args()
    if os.environ.get('H3_R207_PRODUCT_SOURCE_BUNDLE_APPROVED')!='1':raise SystemExit('explicit source-only bundle approval required')
    assert re.fullmatch(r'R5R207\w+Bundle\w*2039',a.bundleName)
    m=a.corrected/'manifest.json';D=json.loads(m.read_text())
    assert D['pilotSourceSHA']=='abfce48b6305bcf6578338f8a6cdc3eb78e21fb5253726361dd83360526918d4'
    assert len(set(a.modules))==2
    src=[];prov=[]
    pre='import FAR5PackedRectLiteralV52039\n'
    for n in a.modules:
        f=a.corrected/(n+'.lean');assert h(f)==D['modules'][f.name]['newSHA']
        assert not (a.corrected/(n+'.PASS')).exists() and not (a.corrected/(n+'.strict.log')).exists()
        s=f.read_text();assert s.startswith(pre)
        src.append(s[len(pre):]);prov.append({'module':n,'source':str(f),'sha':h(f)})
    a.fresh.mkdir(exist_ok=False)
    B=a.fresh/(a.bundleName+'.lean');B.write_text(pre+'\n'.join(src))
    # type audit references every original generated theorem explicitly.
    T=a.fresh/('Check'+a.bundleName+'.lean')
    T.write_text('import '+a.bundleName+'\n'+''.join(f'#check FACombo.R5.{n}.{f}\n#print axioms FACombo.R5.{n}.{f}\n' for n in a.modules for f in ['data_valid','data_sound']))
    owner=a.ownerSource.read_text();oldImports={f'import {n}\n' for n in a.modules}
    outline=[];seen=set()
    for l in owner.splitlines(True):
        if l in oldImports:
            seen.add(l)
            if len(seen)==1:outline.append('import '+a.bundleName+'\n')
        else:outline.append(l)
    assert seen==oldImports
    dst=a.fresh/a.ownerSource.name;dst.write_text(''.join(outline))
    assert [x for x in owner.splitlines(True) if x not in oldImports]==[x for x in dst.read_text().splitlines(True) if x!='import '+a.bundleName+'\n']
    M={'status':'SOURCE ONLY exact two still-unverified product proofs grouped, retained all FQNs and bodies, owner import-only. No Lean or rank.','correctedManifestSHA':h(m),'bundle':B.name,'bundleSHA':h(B),'typeSource':T.name,'typeSHA':h(T),'providers':prov,'ownerPriorSHA':h(a.ownerSource),'ownerNewSHA':h(dst)}
    (a.fresh/'manifest.json').write_text(json.dumps(M,indent=2)+'\n')
if __name__=='__main__':main()
