"""Additional integer consistency audit only. Lean must still check every term.

Usage: python3 check_dag.py path/to/unpacked/modules [more/directories...]
This audit is independent of the searcher's path, merged-list logic and cap formula.
"""
import collections
from hashlib import sha256
from pathlib import Path
import sys,re

def require(v, msg):
    if not v:
        raise ValueError(msg)

def enumerate_direct():
    expected, sizes, hard, counts = {}, collections.Counter(), set(), collections.Counter()
    for a in range(13,25):
        for b in range(35,65):
            L=a+b-2
            by_rank={}
            for c in range(2*L-5,(a-1)*(b-1)):
                r=(a*b*c+L+c-1)//(L+c)
                if a*b-r<=3*b:
                    continue
                key=(a,b,r)
                counts['triples']+=1
                sizes[key]+=1
                by_rank[key]=c
            for (a,b,r),c in by_rank.items():
                counts['endpoints']+=1
                expected[(a,b,c)]=r
                single=min(a//2,b//2,r//c)
                pair=min(a,r//(c//2))
                simple=(b*c<=r+r//a*(b+c-2) or a*c<=r+r//b*(a+c-2)
                        or a*b<=r+single*L
                        or c%2==0 and 3<=pair and 2*a*b<=2*r+pair*L)
                if not simple:
                    hard.add((a,b,c))
                    counts['split_endpoints']+=1
                    counts['split_triples']+=sizes[(a,b,r)]
    return expected,hard,counts

def proof(path,root_counts,operations,expected):
    src=path.read_text()
    keys=re.search(r'Keys : List Nat := \[([0-9,]+)\]',src)
    require(keys,path.name)
    key_list=list(map(int,keys[1].split(',')))
    code=src.split('split_batch_proof "',1)[1].split('"',1)[0]
    leaves=((1,1,1,1,0,0,0),(1,1,1,0,0,0,1),(1,1,1,0,0,1,1),(2,2,3,0,3,3,0))
    nodes=[];outputs=[]
    for line in code.strip().splitlines():
        args=tuple(map(int,line.split()))
        tag=args[0]
        operations[tag]+=1
        if tag in (0,1,2,3):
            require(len(args)==1,line)
            nodes.append(leaves[tag])
        elif tag in (4,5):
            _,a,b,c,r,x,y,z,j=args
            require(0<=j<len(nodes) and nodes[j]==(a,b,c,r,x,y,z),line)
            nodes.append((b,a,c,r,y,x,z) if tag==4 else (a,c,b,r,x,z,y))
        elif tag==6:
            _,a,b,c,d,r,s,x,p,y,q,z,i,j=args
            require(0<=i<len(nodes) and nodes[i]==(a,b,c,r,x,y,z+s),line)
            require(0<=j<len(nodes) and nodes[j]==(a,b,d,s,p,q,z+r),line)
            nodes.append((a,b,c+d,r+s,x+p,y+q,z))
        elif tag==7:
            _,a,b,c,i=args
            require((a,b,c) in expected,line)
            r=expected[(a,b,c)]
            require(0<=i<len(nodes) and nodes[i]==(a,b,c,r,0,0,0),line)
            root_counts[(a,b,c)]+=1
            outputs.append(a+32*b+4096*c)
        else:
            raise ValueError(line)
    require(outputs[::-1]==key_list,path.name)
    return len(nodes),len(outputs)

def main():
    expected,hard,counts=enumerate_direct()
    files={}
    for arg in sys.argv[1:] or ['.']:
        for p in Path(arg).glob('U35A*S*.lean'):
            if not re.fullmatch(r'U35A\d+S\d+\.lean',p.name):
                continue
            require(p.name not in files, f'duplicate source: {p.name}')
            files[p.name]=p
    roots,ops=collections.Counter(),collections.Counter()
    max_nodes=0
    for name,path in sorted(files.items()):
        n,k=proof(path,roots,ops,expected)
        max_nodes=max(max_nodes,n)
        digest=sha256(path.read_bytes()).hexdigest()
        print(name,n,k,digest,flush=True)
    require(set(roots)==hard,'wrong split endpoint set')
    require(all(x==1 for x in roots.values()),'duplicated split endpoint')
    print('AUDIT: per-opcode totals',sorted(ops.items()))
    print('AUDIT: data modules',len(files),'maximum proof nodes per module',max_nodes)
    print('AUDIT: direct enumeration',sorted(counts.items()))
    print('AUDIT: all required split endpoints present exactly once. Not a kernel replay.')
if __name__=='__main__':
    main()
