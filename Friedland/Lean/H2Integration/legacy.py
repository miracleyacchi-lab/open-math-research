"""Reuse the 66 exact BoundedSquare theorems in the research tree.
Only import paths are changed. The proofs are checked as Lean source.
"""
from pathlib import Path
import csv, hashlib, re, json
ROOT=Path(__file__).resolve().parent
REPO=ROOT.parents[2]
SOURCE=REPO/'ResearchVerification/Friedland/SquareH2'
def read(m):return (REPO/Path(*m.split('.')).with_suffix('.lean')).read_text()
def imports(s):return re.findall(r'^import ([\w.]+)',s,re.M)
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def stripped(s):
    return re.sub(r'^import [\w.]+ *\n','',s,flags=re.M)
def grid(work):
    for name,imp,mods in [('GridBase','SquareNew',['DistinguishedGrid','TransposeMinor1009'])]+[
        (f'Grid{x}','GridBase',[f'GridAnchor{x}'+t for t in ('Input','Rank','')]) for x in (7,9,11)]:
        res=f'import {imp}\n'
        for m in mods:
            src=(SOURCE/(m+'.lean')).read_text()
            res+='\nsection\n'+stripped(src)+'\nend\n'
        if name!='GridBase':
            res+='#print axioms ResearchVerification.Friedland.SquareH2.'+mods[-1]+'.square\n'
        (work/(name+'.lean')).write_text(res)
        if name!='GridBase':
            short=res.replace('import GridBase','import PackedTransfer').replace('TransposeMinor1009.','PackedTransfer.')
            short=short.replace(')) checked', ')) (by decide) checked')
            assert short.count('PackedTransfer.check minor')==1
            assert short.count('PackedTransfer.surjective')==1
            assert short.count(')) (by decide) checked')==1
            (work/('Light'+name[4:]+'.lean')).write_text(short)

TARGET='OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2'
SCOPE='ResearchVerification.Friedland.SquareH2'
def discover():
    pending={(int(r['a']),int(r['m'])):int(r['new_index'])
             for r in csv.DictReader((ROOT/'finite/pending66.csv').read_text().splitlines())}
    assert set(pending.values())==set(range(66))
    found={}
    for f in sorted(SOURCE.glob('*.lean')):
        s=f.read_text()
        for t,a,m in re.findall(r'^theorem (\w+) *: *(?:SquareWidthAnchors\.)?BoundedSquare (\d+) (\d+) *:=',s,re.M):
            key=(int(a),int(m))
            if key not in pending: continue
            n=pending[key]
            u=SCOPE+'.'+f.stem
            assert n not in found and 'namespace '+u+'\n' in s,(n,u)
            found[n]=(*key,u,t)
    assert len(found)==66
    return [found[n] for n in range(66)]

def prepare(work,write_index=False):
    rows=discover()
    grid(work)
    provided={u:p.stem for p in (ROOT/'base').glob('*.lean') if p.stem!='RectOpen'
              for u in re.findall(r'^-- (ResearchVerification\.[\w.]+)',p.read_text(),re.M)}
    src={}
    def walk(m):
        if m in src:return
        s=read(m)
        src[m]=s
        for i in imports(s):
            if i.startswith('ResearchVerification.'):walk(i)
    for a,m,u,t in rows: walk(u)
    assert len(src)==1301
    used={}
    def convert(m):
        if m in provided:return provided[m]
        if m in used:return used[m]
        out='Reuse'+m.rsplit('.',1)[-1]
        assert out not in used.values(),out
        used[m]=out
        s=src[m]
        dep=list(dict.fromkeys(convert(i) if i.startswith('ResearchVerification.') else i for i in imports(s)))
        assert not any(i.startswith('ResearchVerification.') for i in dep)
        new=''.join('import '+x+'\n' for x in dep)+stripped(s)
        assert stripped(new)==stripped(s)
        (work/(out+'.lean')).write_text(new)
        return out
    def ar(m):
        return ('Grid'+m.split('GridAnchor')[1]) if '.GridAnchor' in m else convert(m)
    names=[ar(u) for _,_,u,_ in rows]
    if write_index:
        with (ROOT/'finite/legacy66.csv').open('w') as f:
            z=csv.writer(f,lineterminator='\n')
            z.writerow(['new_index','a','m','module','theorem','source_sha256'])
            for j,(a,m,u,t) in enumerate(rows):z.writerow([j,a,m,u,t,sha(src[u])])
    else:
        pins=list(csv.DictReader((ROOT/'finite/legacy66.csv').read_text().splitlines()))
        assert len(pins)==66
        for j,(a,m,u,t) in enumerate(rows):
            assert list(pins[j].values())==[str(j),str(a),str(m),u,t,sha(src[u])]
    digest=sha(''.join(m+' '+sha(src[m])+'\n' for m in sorted(src)))
    lock=ROOT/'finite/legacy.sha256'
    if write_index:lock.write_text(digest+'\n')
    assert lock.read_text().strip()==digest,'The source dependency tree changed'
    (work/'legacy-modules.json').write_text(json.dumps(used,indent=2))
    # This check is deliberately separate from the file providing actual proofs.
    header='namespace '+SCOPE+'.Reuse\nopen SquareWidthAnchors Additional\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    footer='end '+SCOPE+'.Reuse\n'
    lit=','.join(f'({a},{m})' for a,m,_,_ in rows)
    data='import AxisTables\n'+header
    data+='def addresses : Array (ℕ × ℕ) := #['+lit+']\n'
    data+='def atRow (i : Fin 66) := addresses[i.val]?.getD (0,0)\n'
    data+='theorem matches_table : ∀ i, nextPair i = atRow i := by decide +kernel\n'
    data+='def Cases := ∀ i, BoundedSquare (atRow i).1 (atRow i).2\n'
    data+='theorem dispatch (h : Cases) (i : Fin 66) : BoundedSquare (nextPair i).1 (nextPair i).2 := by\n  rw [matches_table]\n  exact h i\n'
    data+='#print axioms matches_table\n#print axioms dispatch\n'+footer
    (work/'LegacyTable.lean').write_text(data)
    out='import LegacyTable\n'+''.join('import '+i+'\n' for i in names)+header
    out+='theorem verifiedCases : Cases := by\n  intro i\n  fin_cases i\n'
    for a,m,u,t in rows:out+=f'  · exact {u}.{t}\n'
    out+='#print axioms verifiedCases\n'+footer
    (work/'Legacy66.lean').write_text(out)
    out='import Legacy66\nimport SegmentedFrontier\n'+header
    out+='theorem square : '+TARGET+' := by\n  apply Collected.remaining.mpr\n  exact ⟨fun j => dispatch verifiedCases (smallIndex j), fun j => dispatch verifiedCases (highIndex j)⟩\n'
    out+=footer+'#oma_guard proof '+SCOPE+'.Reuse.square '+TARGET+'\n#print axioms '+SCOPE+'.Reuse.square\n'
    (work/'SquareAll.lean').write_text(out)
    print('Sources',len(src),'separate modules',len(used),'theorem references',len(names),'digest',digest)
