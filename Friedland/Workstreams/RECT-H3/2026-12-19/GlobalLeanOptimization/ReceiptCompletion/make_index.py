"""Build a read-only receipt index by donor size.
Rows are untrusted input; Lean checks key and receipt when it reads a row.
"""
import collections,json,pathlib,sys
p=pathlib.Path(sys.argv[2])
data=json.load(open(sys.argv[1]))
assert len(data)==2489 and sum(len(r[-1]) for r in data)==2606
bs=collections.defaultdict(list)
def digits(a):
    assert 0<=a<4096
    return [a%64,a//64]
for (m,d,q,f,w,p0),lo,hi,rs in data:
    raw=digits(m)+[d,q,f+2*w+4*p0+8*len(rs)]+digits(lo)+digits(hi)
    raw += [x for _,_,i,j in rs for x in (i,j)]
    assert all(0<=x<64 for x in raw)
    bs[m].append(raw)
out=[]
for i in range(max(bs)+1):
    vals=[x for row in bs[i] for x in row]
    code=hex(sum(x<<(6*j) for j,x in enumerate(vals)))
    out.append(f'  ({code},{len(bs[i])})')
p.write_text(
  'import CenteredShapeEnvelope\nnamespace RectangularH3.Centered.ResidueGridAudit\n'
  'def receiptBins : Array (Nat × Nat) := #[\n'+',\n'.join(out)+'\n]\n'
  'end RectangularH3.Centered.ResidueGridAudit\n')
