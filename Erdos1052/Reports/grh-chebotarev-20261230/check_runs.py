"""Validate search log coverage and produce the still open prefixes.
This checks records, not the truth of the search algorithm. Rerun it as in transfer.md.
"""
import gzip,json,sys
from pathlib import Path
from math import prod
if not __debug__:raise RuntimeError('assertions required')
folder=Path(__file__).parent
logs=json.loads(gzip.decompress((folder/'enumerations.json.gz').read_bytes()))
inputs=(folder/'remaining.in').read_text().splitlines()
pending={0:[],1:[]}
def inspect(name,cap,parts,budget):
    totals=[None,None]
    sets=[set(),set()]
    count=[0,0]
    depth=[0,0]
    for j in range(parts):
        it=iter(logs[name+'-'+str(j)+'.log'].splitlines())
        for i,row in enumerate(inputs):
            assert next(it)==f"shard {j} {parts} {budget}"
            if cap:assert next(it)==f"KMAX {cap}"
            open_rows=0
            for line in it:
                if line.startswith("partition "):break
                a,b=line.split(" |")
                state,k,num,z,h=a.split()
                k=int(k)
                assert state in ("closed","pending")
                assert k>0 and (k-1)%parts==j and k not in sets[i]
                assert 0<int(num)<=budget
                sets[i].add(k)
                if state=="pending":
                    assert cap==0 and int(num)==budget
                    path=tuple(map(int,b.split()))
                    assert all(3<=u<=128 for u in path)
                    assert int(h)==sum(((v+1)&-(v+1)).bit_length()-1 for v in path)
                    pending[i].append((k,int(z),int(h),path))
                    open_rows+=1
            assert line.startswith(f"partition pending {open_rows} of ")
            n=int(line.split()[-1])
            if totals[i] is None:totals[i]=n
            assert n==totals[i]
            done=next(it)
            assert done.startswith("done "+row+" | ")
            nodes,extended,m,hits=map(int,done.split(" | ")[1].split())
            assert 0<=extended<=nodes and m<=98 and hits==0
            count[i]+=nodes
            depth[i]=max(depth[i],m)
        assert next(it)=="complete 2" and not list(it)
    for i,n in enumerate(totals):assert sets[i]==set(range(1,n+1))
    print(name,'visits',count,'sum',sum(count),'prefixes',totals,'max m',depth,'no recorded hits')
inspect('first32',32,6,3000000)
inspect('first48',48,7,7500000)
inspect('secondary64',64,5,10000000)
inspect('first80',80,8,100000000)
inspect('open',0,5,750000)
for i in range(2):
    common=sorted(set.intersection(*(set(t[-1]) for t in pending[i])))
    minimum=min(t[2]-len(t[-1]) for t in pending[i])
    assert len(pending[i])==(50,42)[i] and common==([5,11,19],[11])[i]
    print("unbounded x",8+i,"pending",len(pending[i]),"common",common,"min partial excess",minimum)
out='x\tprefix\tz\th\tcomponents\n'+''.join(f'{8+i}\t{k}\t{z}\t{h}\t'+' '.join(map(str,path))+'\n'
    for i in range(2) for k,z,h,path in sorted(pending[i]))
if '--write' in sys.argv:(folder/'residual.tsv').write_text(out)
else:assert (folder/'residual.tsv').read_text()==out

for cutoff in [4,9]:
    batches={}
    states=nodes=0
    for j in range(6):
        lines=logs[f"projection{cutoff}-{j}.log"].splitlines()
        assert lines[-1]==f"complete {j} 6"
        if j==0:assert 'prefix 40 0' in lines
        for line in lines[:-1]:
            if line.startswith('prefix '):continue
            name,m,p,num,n,peak,solutions=line.split()
            assert name=='batch' and int(solutions)==0
            m=int(m)
            assert m not in batches and (j==0 if m==1 else m%6==j)
            batches[m]=int(p)
            states+=int(num)
            nodes+=int(n)
    assert sorted(batches)==[1]+list(range(cutoff,41))
    print("x=11..13, e<=13, cutoff",cutoff,"inputs",states,"visits",nodes,"zero records")
states=nodes=0
batches=set()
for j in range(6):
    lines=logs[f'extended-{j}.log'].splitlines()
    assert lines[-1]==f'complete {j} 6'
    if j==0:assert 'prefix 40 0' in lines
    for line in lines[:-1]:
        if line.startswith('prefix '): continue
        name,m,p,num,n,peak,solutions=line.split()
        assert name=='batch' and int(solutions)==0
        m=int(m)
        assert m not in batches and (j==0 if m==1 else m%6==j)
        batches.add(m)
        states+=int(num)
        nodes+=int(n)
assert sorted(batches)==[1]+list(range(4,41))
print("x=11..16, e<=16, cutoff 4 inputs",states,"visits",nodes,"zero records")
