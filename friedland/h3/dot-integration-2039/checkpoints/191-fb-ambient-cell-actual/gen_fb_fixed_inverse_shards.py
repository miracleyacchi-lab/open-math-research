#!/usr/bin/env python3
"""SOURCE-ONLY exact textual sharding of the existing FOUR large packed
inverse certificates. No numerical calculation at all, no rank search,
no retry of accepted n57. All original data and every theorem proof body
byte-identical. New imports only; original source remains untouched.

Run ONLY with explicit frozen provider name(s), only when parent authorizes.
The final module has same FQNs; do not import monolith and sharded variant
together. Eight checked interval declarations per shard by default; choose
the number once initially from resource gate. Every data/interval/aggregate
module must be independently strict/type/K accepted before final adoption.
"""
from pathlib import Path
import hashlib,json,re,sys
W=Path(__file__).resolve().parent
p=W/'FB-FourPackedInverse-SourceOnly-Ledger.json'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='fcb5fb57fa134b7fca0122d01cd8f0d5ed66f95e8804a993cd37d56c793e6e18'
data=json.loads(p.read_text())
large={x['new']:x for x in data['inverse'] if x['n'] in (392,435)}
assert len(large)==4
assert len(sys.argv)>1
names=sys.argv[1:];assert set(names)<=set(large) and len(set(names))==len(names)
groupsize=8
records=[]
def put(mod,body,imports,ns,checks):
    f=W/(mod+'.lean');t=W/(mod+'Type.lean')
    assert not f.exists() and not t.exists(),f'no overwrite {mod}'
    pre=''.join('import '+m+'\n' for m in imports)+'open Matrix\nopen scoped BigOperators\nnamespace '+ns+'\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 32000000\n'
    # Check only literal declaration outputs; exact data values are the
    # original SHA-pinned source. Axiom names audited on each theorem.
    f.write_text(pre+body+'\nend '+ns+'\n')
    t.write_text('import '+mod+'\n'+''.join('#check @'+ns+'.'+x+'\n#print axioms '+ns+'.'+x+'\n' for x in checks))
    records.append({'module':mod,'imports':imports,'source_sha':hashlib.sha256(f.read_bytes()).hexdigest(),'type_sha':hashlib.sha256(t.read_bytes()).hexdigest(),'bytes':f.stat().st_size,'literal_decls':checks})
for nm in names:
    row=large[nm];src=W/(nm+'.lean');body=src.read_text();assert hashlib.sha256(src.read_bytes()).hexdigest()==row['source_sha']
    ns=row['ns'];n=row['n'];suffix='Shard8'
    # Split original *exact* data blocks at declaration starts.
    st=body.index('abbrev K := ZMod 1009\n')
    first=body.index('def ARowData : Array Nat :=')
    tail=body.index('def IA (i j:')
    namesD=['ARow','CRow','QRow','PC','PQ']
    starts=[body.index('def '+x+'Data : Array Nat :=') for x in namesD]+[tail]
    assert starts[0]==first
    dataMods=[]
    for x,a,b in zip(namesD,starts,starts[1:]):
        mod=nm+suffix+x
        put(mod,body[a:b],['FBPackedInverseRowsV2'],ns,[x+'Data',x])
        dataMods.append(mod)
    at=body.index('theorem spreadCPart0')
    # The abbreviation and IA/IInv declarations are retained literally,
    # and no original data declaration is relocated a second time.
    raw=nm+suffix+'Data'
    put(raw,body[st:first]+body[tail:at],dataMods,ns,['K','IA','IInv'])
    # Isolate unchanged interval declaration lines and original assembly.
    allDecls=[];finalImports=[]
    for nameT,nameNext in [('spreadC','spreadQ'),('spreadQ','dotTest'),('dotTest','Iinverse')]:
        start=body.index('theorem '+nameT+'Part0')
        agg=body.index('theorem '+nameT+' :',start)
        stop=body.index('theorem '+nameNext+('Part0' if nameNext!='Iinverse' else ' :'),agg)
        parts=body[start:agg].splitlines(keepends=True)
        assert parts and all(re.match(r'theorem '+nameT+r'Part\d+ : .* := by decide \+kernel\n$',l) for l in parts)
        expected=8 if nameT!='dotTest' else 2
        offsets=[int(re.match(r'theorem '+nameT+r'Part(\d+)',l)[1]) for l in parts]
        assert offsets==list(range(0,n,expected))
        subs=[]
        for idx in range(0,len(parts),groupsize):
            xs=parts[idx:idx+groupsize]
            mod=nm+suffix+nameT+'Chunk'+str(idx//groupsize).zfill(3)
            checks=[re.match(r'theorem (\w+)',l)[1] for l in xs]
            put(mod,''.join(xs),[raw],ns,checks);subs.append(mod)
        aggM=nm+suffix+nameT+'All'
        put(aggM,body[agg:stop],subs,ns,[nameT])
        finalImports.append(aggM)
    start=body.index('theorem Iinverse :')
    end=body.rindex('end '+ns)
    # Final uses all 3 aggregate inputs literally and original exact proof.
    final=nm+suffix+'Final'
    put(final,body[start:end],finalImports,ns,['Iinverse'])
    # Only exact import substitution at the consumer MRef, no change to
    # projected rows, selected inverse or their index formulas.
    rr=[x for x in data['stages'] if x['new'].endswith('MRef') and ('import '+nm+'\n') in (W/(x['new']+'.lean')).read_text()]
    assert len(rr)==1
    consumer=rr[0]['new'];old=W/(consumer+'.lean');assert hashlib.sha256(old.read_bytes()).hexdigest()==rr[0]['source_sha']
    # Subsequent entry/local/final module import-only chain is preserved
    # in a distinct future path if parent selects this sharded provider.
    for newmod,prior,srch in [(consumer+'Shard8',consumer,nm)]:
        t=old.read_text().replace('import '+nm+'\n','import '+final+'\n')
        f=W/(newmod+'.lean');assert not f.exists();f.write_text(t)
        records.append({'module':newmod,'source_sha':hashlib.sha256(f.read_bytes()).hexdigest(),'bytes':f.stat().st_size,'imports':re.findall(r'^import (\S+)',t,re.M),'literal_decls':'unchanged consumer'})
    for name in ['Entry','Local','']:
        oldm=consumer.removesuffix('MRef')+name
        prior=consumer if name=='Entry' else consumer.removesuffix('MRef')+('Entry' if name=='Local' else 'Local')
        old=W/(oldm+'.lean');s=old.read_text();r=[x for x in data['stages'] if x['new']==oldm];assert len(r)==1 and hashlib.sha256(old.read_bytes()).hexdigest()==r[0]['source_sha']
        t=s.replace('import '+prior+'\n','import '+prior+'Shard8\n')
        assert t!=s
        f=W/(oldm+'Shard8.lean');assert not f.exists();f.write_text(t)
        records.append({'module':oldm+'Shard8','source_sha':hashlib.sha256(f.read_bytes()).hexdigest(),'bytes':f.stat().st_size,'imports':re.findall(r'^import (\S+)',t,re.M),'literal_decls':'unchanged consumer'})
out=W/('FB-FixedShards-SourceOnly-'+'.'.join(names)+'.json')
assert not out.exists()
out.write_text(json.dumps(records,indent=2)+'\n')
print(out.name,hashlib.sha256(out.read_bytes()).hexdigest(),len(records))
