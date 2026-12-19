"""Packed receipt source; the Lean kernel checks the decoded values."""
import json,pathlib,sys
data=json.load(open(sys.argv[1]))
assert len(data)==2489
def d(x):
    assert 0<=x<64
    return chr(48+x)
def dd(x):return d(x//64)+d(x%64)
def packed(row):
    (m,delta,q,f,c,p),L,H,ws=row
    def digits(a): return [a%64,a//64]
    return digits(m)+[delta,q,f+2*c+4*p+8*len(ws)]+digits(L)+digits(H)+[x for _,_,k,l in ws for x in (k,l)]
def encode(rows):
    vals=[x for row in rows for x in packed(row)]
    return hex(sum(y << (6*i) for i,y in enumerate(vals)))
s='''import CenteredReceiptNatCodec
namespace RectangularH3.Centered.PackedNatCatalogue
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
def good (r : Option (List IntervalReceipt)) (n w : Nat) : Bool :=
  match r with
  | none => false
  | some rows => decide (rows.length=n ∧ (rows.map (fun r => r.windows.length)).sum=w) && rows.all IntervalReceipt.accept
'''
tags=[]
totals=[]
for i,j in enumerate(range(0,len(data),80)):
    t=f'{i:02}'; tags.append(t); subset=data[j:j+80]; count=sum(len(a[3]) for a in subset); totals.append(count)
    s+=f'''def data{t} := decodeReceiptsN {encode(subset)} {len(subset)}
theorem ok{t} : good data{t} {len(subset)} {count} = true := by decide +kernel
'''
s+='\ndef catalogueParts : List (Option (List IntervalReceipt) × Nat × Nat) := [\n'+',\n'.join(f'  (data{t}, {min(80,len(data)-80*i)}, {totals[i]})' for i,t in enumerate(tags))+'\n]\n'
s+='\ntheorem parts_good : catalogueParts.all (fun p => good p.1 p.2.1 p.2.2) = true := by\n'
s+='  simp only [catalogueParts, List.all_cons, List.all_nil, '+', '.join(f'ok{t}' for t in tags)+', Bool.and_self]\n'
s+='''\ntheorem member_mass (rows : List IntervalReceipt) (n w : Nat)
    (hin : (some rows,n,w) ∈ catalogueParts) (r : IntervalReceipt) (hr : r ∈ rows)
    (y : ℤ) (hlo : r.lo≤y) (hhi : y≤r.hi) (hp : y%2=r.par) : r.packet.mass y := by
  have h := List.all_eq_true.mp parts_good (some rows,n,w) hin
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact r.sound (List.all_eq_true.mp h.2 r hr) y hlo hhi hp

#print axioms member_mass
end RectangularH3.Centered.PackedNatCatalogue
'''
pathlib.Path(sys.argv[2]).write_text(s)
