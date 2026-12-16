"""Recheck all source hashes, packet ordering, per-module compiler records, and recorded direct imports.
Pass seven packet directories in their publication order. --audit <dir> additionally verifies the receipt set.
No external packages or trusted computation in the Lean proof itself."""
from pathlib import Path
from collections import Counter
import hashlib,re,gzip,argparse
def digest(data): return hashlib.sha256(data).hexdigest()
def table(file):
    ret={}
    for line in file.read_text().splitlines():
        h, fn = line.split()
        assert fn not in ret and re.fullmatch('[0-9a-f]{64}',h)
        ret[fn] = h
    return ret
def inspect(packets,audit=None):
    deps={}; ordered=[]; sha={}; binary={}; runs=[]; imports={}
    for root in packets:
        for fn,h in table(root/'SHA256SUMS').items():
            assert digest((root/fn).read_bytes())==h,(root,fn)
        order=(root/'ORDER').read_text().split()
        src=table(root/'SOURCE_SHA256')
        obj=table(root/'BINARY_SHA256')
        assert set(src)=={m+'.lean' for m in order}
        assert set(obj)=={m+'.olean' for m in order}
        for m in order:
            assert m not in ordered, m
            ordered.append(m)
            fn=m+'.lean';f=root/fn
            data=f.read_bytes() if f.exists() else gzip.decompress(b''.join(s.read_bytes() for s in sorted(root.glob(fn+'.gz.*'))))
            sha[m]=digest(data)
            assert sha[m]==src[fn], m
            binary[m]=obj[m+'.olean']
            text=data.decode()
            assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text), m
            imports[m]=re.findall(r'^import\s+([A-Za-z_0-9.]+)',text,re.M)
            log=(root/(m+'.log')).read_text()
            match=re.search('^exit 0 seconds ([0-9.]+) rss KiB (\\d+)$',log,re.M)
            assert match,m
            runs.append((m,float(match[1]),int(match[2])))
    local=set(ordered)
    assert len(local)==62
    foreign=set()
    for m in ordered:
        deps[m]=set(imports[m])&local
        foreign.update(set(imports[m])-local)
        for d in deps[m]:assert ordered.index(d)<ordered.index(m),(d,m)
    live={'NarrowFinal28'}
    for m in reversed(ordered):
        if m in live:live.update(deps[m])
    print('compiled',len(ordered),'in_final_closure',len(live),'unused',sorted(local-live))
    print('direct_external_imports',','.join(sorted(foreign)))
    print('maximum_compile_rss_KiB',max(x[2]for x in runs))
    print('sum_of_recorded_compile_seconds',round(sum(x[1] for x in runs),2))
    if audit:
        known={}
        for line in (audit/'receipts.tsv').read_text().splitlines()[1:]:
            m,srcsha,objsha,method,file=line.split('\t')
            assert m in local and m not in known and sha[m]==srcsha and binary[m]==objsha
            log=(audit/file).read_text()
            assert re.search('^exit 0 ',log,re.M)
            marker={'CLI':'replaying','driver':'checked'}[method]
            assert (marker+' '+m) in log.splitlines()
            known[m]=method
        assert set(known)==local,local-set(known)
        print('replay_receipts',len(known),dict(Counter(known.values())))
    return ordered,sha,binary,imports,live
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('packets',nargs=7,type=Path)
    parser.add_argument('--audit',type=Path)
    args=parser.parse_args()
    inspect(args.packets,args.audit)
