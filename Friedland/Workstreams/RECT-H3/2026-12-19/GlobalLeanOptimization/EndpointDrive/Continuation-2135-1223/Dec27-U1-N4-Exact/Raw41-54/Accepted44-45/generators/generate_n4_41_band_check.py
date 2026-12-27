"""First actual N4 5022-square LU interval. Codes the full lower/upper
rows explicitly by native digits, including offsets; local slices reference
stable global row IDs. All five edges, decompositions and matrix-row
identities kept separate. This is NOT a whole-Grid request."""
from pathlib import Path
import numpy as np,struct,sys
sys.set_int_max_str_digits(100000)
p=Path(__file__).resolve().parent;d=p/'n4-41-lu';w=p/'work';N=5022;f=(d/'nonzero-5022-minor.u16').open('rb');perm=np.fromfile(f,'<i4',N);q=(d/'quotient-row-aligned-5022.u32').open('rb');A=np.memmap(d/'A.u16',dtype='<u2',mode='r',shape=(5043,N))
lo=[];up=[];rows=[];quota=[]
for i in range(N):
 l,r=struct.unpack('<ii',f.read(8));a=np.fromfile(f,'<u2',i-l+1);b=np.fromfile(f,'<u2',r-i+1)
 L,R=struct.unpack('<ii',q.read(8));v=np.fromfile(q,'<u4',R-L+1);assert L==l
 lo.append(l);up.append(int.from_bytes(b.astype('<u4').tobytes(),'little'));quota.append(int.from_bytes(v.tobytes(),'little'));rows.append((sum(int(c)<<(10*j) for j,c in enumerate(a)),int.from_bytes(A[perm[i],L:R+1].astype('<u4').tobytes(),'little')))
alg="""import Mathlib.Data.Nat.Basic
namespace RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
/-- One correctly aligned packed dot product across the exact raw U
rows. Lower coefficients are original 10-bit digits (1009 prime), upper
rows use 32-bit native result slots. No unsafe computation or axiom. -/
def loTimesUpper32 (u : Array Nat) : Nat → Nat → Nat → Nat
 | _,_,0 => 0
 | lo,s,n+1 => (lo%1024)*u[s]! + 4294967296*(loTimesUpper32 u (lo/1024) (s+1) n)
structure TrueRow where
 lo : Nat
 start : Nat
 len : Nat
 actual : Nat
 quo : Nat
def actualPackedRowOkay (u : Array Nat)(c:TrueRow):Bool:=
 loTimesUpper32 u c.lo c.start c.len == c.actual + 1009*c.quo
end RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27
"""
base=w/'U1N4TrueOriginalBandedLUPackedRowComputationDec27.lean'
if base.exists():assert base.read_text()==alg
else:base.write_text(alg)
s0=int(sys.argv[1]);t0=int(sys.argv[2]);sl=min(lo[s0:t0]);name=f'U1N4TrueOriginalBandedLUPackedRow{s0:04d}Through{t0-1:04d}Dec27';prefix=f'chunk{s0}_{t0}'
s='import U1N4TrueOriginalBandedLUPackedRowComputationDec27\nnamespace RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27\nset_option maxRecDepth 100000\nset_option maxHeartbeats 6000000\n'
s+=f'def {prefix}Upper : Array Nat := #['+',\n'.join(map(str,up[sl:t0]))+']\n'
s+=f'def {prefix}Rows : List TrueRow := ['+',\n'.join(f'⟨{rows[i][0]},{lo[i]-sl},{i-lo[i]+1},{rows[i][1]},{quota[i]}⟩' for i in range(s0,t0))+']\n'
s+=f'theorem genuine_LU_row_checks_{s0}_through_{t0-1}_dec27 : {prefix}Rows.all (actualPackedRowOkay {prefix}Upper) = true := by decide\n#print axioms genuine_LU_row_checks_{s0}_through_{t0-1}_dec27\nend RectangularH3.Backwards107.YearEnd.N4ExactRawLUDec27\n'
(w/(name+'.lean')).write_text(s);print(name,len(s.encode()),sl)
