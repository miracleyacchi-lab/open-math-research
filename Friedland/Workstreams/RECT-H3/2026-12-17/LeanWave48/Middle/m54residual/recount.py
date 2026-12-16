#!/usr/bin/env python3
"""Scoped key bookkeeping only. Every proof of rank lives in Lean."""
import argparse, collections, hashlib, json, re
from pathlib import Path
import count

def manifest_checked(folder):
    paths={}
    for line in (folder/'SHA256SUMS').read_text().splitlines():
        h,path=line.split('  ',1)
        resolved=(folder/path).resolve()
        assert folder.resolve() in resolved.parents and resolved.is_file(), path
        assert len(h)==64 and hashlib.sha256(resolved.read_bytes()).hexdigest()==h, path
        assert path not in paths
        paths[path]=h
    return paths

def proof_log(p,receipt,stem):
    s=p.read_text()
    assert re.search(r'^'+re.escape(stem)+r' exit 0\s+[0-9]',receipt.read_text(),re.M)
    assert 'sorryAx' not in s and 'error:' not in s
    for a in re.findall(r'depends on axioms: \[([^\]]+)\]',s):
        assert set(a.split(', '))<=set(('propext','Classical.choice','Quot.sound'))
    return s

def main():
    p=argparse.ArgumentParser()
    p.add_argument('baseline',type=Path,help='Early47Report.log with sibling SHA256SUMS')
    p.add_argument('separate',type=Path,help='frozen Plateaus42Verified directory')
    p.add_argument('batches',type=Path,nargs='+',help='exact accepted batch source files')
    p.add_argument('--out',type=Path,required=True,help='new directory for reports')
    args=p.parse_args()
    count.signed(args.baseline)
    allkeys=count.parse_report(args.baseline)
    verified=set();seen=[]
    for b in args.batches:
        s=count.records(b)
        k=set(s)
        assert len(k)==len(s) and not (k & verified) and k <= allkeys
        seen.append({'source':b.name,'sha256':count.digest(b),'log_sha256':count.digest(b.with_suffix('.log')),'counts':count.summary(k)})
        verified|=k

    needed={'SCALAR_CHECK.json','PairPlateaus42.lean','logs/PairPlateaus42.log','logs/RECEIPT.txt','tally-plateaus42.json'}
    assert needed<=manifest_checked(args.separate).keys()
    pkt=args.separate; source=pkt/'PairPlateaus42.lean'
    logs=proof_log(pkt/'logs/PairPlateaus42.log',pkt/'logs/RECEIPT.txt','PairPlateaus42')
    assert re.search(r'^\S*Plateaus42\.keyed\x27 depends on axioms: \[',logs,re.M)
    sc=json.loads((pkt/'SCALAR_CHECK.json').read_text())
    assert sc['sha256']==count.digest(source)
    t=json.loads((pkt/'tally-plateaus42.json').read_text())
    k=set()
    for x in t['added_keys']:
        a,b,e=(x[n]for n in ('a','b','E'))
        q=(a,b,e)
        assert q not in k and q in allkeys
        assert count.interval(q)==tuple(x[n]for n in ('lo','hi','R'))
        k.add(q)
    assert count.summary(k)==(3,12) and not (k & verified)
    assert k=={(x['a'],x['b'],x['E'])for x in sc['records']}
    seen.append({'source':source.name,'sha256':count.digest(source),'log_sha256':count.digest(pkt/'logs/PairPlateaus42.log'),'counts':count.summary(k)})
    verified|=k

    left=allkeys-verified
    assert len(left)+len(verified)==len(allkeys)
    output=args.out
    output.mkdir(exist_ok=False)
    print('wing47',*count.summary(allkeys))
    for q in seen:print(q['source'],*q['counts'])
    print('certified-union',*count.summary(verified))
    print('left',*count.summary(left))
    (output/'SUMMARY.json').write_text(json.dumps({'scope':'Wing47 minus these batches only','baseline_sha256':count.digest(args.baseline),'batches':seen,'verified':count.summary(verified), 'left':count.summary(left)},indent=2)+'\n')
    by=collections.defaultdict(list)
    for a,b,e in sorted(left):by[(a,b)].append(e)
    with (output/'MASKS.tsv').open('x')as f:
        print('a','b','keys','deficit_mask',sep='\t',file=f)
        restored=set()
        for a in range(13,25):
            for b in range(a,65):
                es=by[(a,b)]; m=sum(1<<d for d in es)
                assert m.bit_count()==len(es)
                print(a,b,len(es),m,sep='\t',file=f)
                restored|={(a,b,e)for e in range(m.bit_length())if m>>e&1}
        assert restored==left
    with (output/'BY_FIRST_AXIS.tsv').open('x')as f:
        print('a','base_keys','base_triples','verified_keys','verified_triples','left_keys','left_triples',sep='\t',file=f)
        for a in range(13,25):
            groups=(allkeys,verified,left)
            print(a,*(r for g in groups for r in count.summary({k for k in g if k[0]==a})),sep='\t',file=f)
    assert __debug__

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    main()
