"""Independent bookkeeping. The Lean Batch proofs and coverage theorems, not this script, certify the outputs."""
import pathlib,re,sys,hashlib

def rank(a,b,c):
    return (a*b*c+a+b+c-3)//(a+b+c-2)

def pair(a,b,c,r):
    k=min(a,r//(c//2))
    return c%2==0 and k>=3 and 2*a*b<=2*r+k*(a+b-2)

def quick(a,b,c):
    r=rank(a,b,c)
    return (b*c<=r+(r//a)*(b+c-2) or
            a*c<=r+(r//b)*(a+c-2) or
            a*b<=r+min(r//c,a//2,b//2)*(a+b-2) or
            pair(a,b,c,r) or pair(a,c,b,r) or pair(b,c,a,r))

def code(a,b,c):
    return a+32*b+4096*c

def check(p):
    totals=[0,0,0,0]
    rest=[]
    rows=sorted(p.glob('Early29Reg*.lean'))
    assert rows
    for row in rows:
        a=int(row.stem[10:])
        triples=[(b,c) for b in range(a,65) for c in range(b+1,b+a+3)]
        assert all(c < (a-1)*(b-1) for b,c in triples)
        required=[code(a,b,c) for b,c in triples if not quick(a,b,c)]
        assert len(set(required))==len(required)
        doc=row.read_text()
        shards=re.findall(r'^import (Early29A[0-9]+[MN][0-9]+)$',doc,re.M)
        dispatched=[]
        proofs=[(p/(shard+'.lean')).read_text() for shard in shards] if shards else [
            x for x in doc.split('namespace RectangularH3.Middle29.Early') if 'split_batch_proof "' in x]
        assert proofs
        for blob in proofs:
            roots=[code(*map(int,l.split()[1:4])) for l in blob.splitlines() if l.startswith('7 ')]
            keys=list(map(int,re.search(r'Keys : List Nat := \[(.*)\]',blob).group(1).split(',')))
            assert roots[::-1]==keys
            dispatched.extend(keys)
        rr=list(map(int,re.search(r'def rest\d+ : List Nat := \[(.*)\]',doc).group(1).split(',')))
        assert sorted(dispatched+rr)==sorted(required)
        rest.extend([(key%32,key//32%128,key//4096) for key in rr])
        report=[len(triples),len(triples)-len(required),len(dispatched),len(rr)]
        print(a,*report)
        totals=[x+y for x,y in zip(totals,report)]
    print('sum',*totals)
    if (p/'Early30Registry.lean').is_file():
        assert len(rows)==12
        text=(p/'Early30Core.lean').read_text().split('def outstanding')[1].split('def valid')[0]
        literals=[tuple(map(int,triple)) for triple in re.findall(r'\((\d+),(\d+),(\d+)\)',text)]
        assert sorted(rest)==sorted(literals) and len(rest)==len(set(rest))
        print('literal list exact',len(rest))
    return sorted(rest)

if __name__=='__main__':
    print('a total quick route remainder')
    check(pathlib.Path(sys.argv[1] if len(sys.argv)>1 else '.'))
