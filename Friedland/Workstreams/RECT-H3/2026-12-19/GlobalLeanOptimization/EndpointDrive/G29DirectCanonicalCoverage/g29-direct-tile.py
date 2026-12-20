import sys,json, numpy as np, importlib.util
from pathlib import Path
d=Path('/tmp/h3-conn/src');p=Path('/tmp/h3-external-spec/G29/evidence')
sp=importlib.util.spec_from_file_location('g',p/'g29_25_47_75.py');g=importlib.util.module_from_spec(sp);sp.loader.exec_module(g)
k,a,b,m,n=map(int,sys.argv[1:]);T=min(a+m,b+n);P,Q=divmod(b,46);assert Q+n<=46 and b+n<=1103
A=np.load(f'/tmp/h3-g29-integration/leading-masked/bank{k}.npz');N=1103
L=np.eye(N,dtype=np.int64);L[np.tril_indices(N,-1)]=A['lower']
U=np.diag(A['diagonal'].astype(np.int64));U[np.triu_indices(N,1)]=A['upper']
ids=json.loads(Path('/tmp/h3-g29-integration/block01-side-q.json').read_text())['sides'][str(k)]['physical_ids']
r=g.rows((0,1)); pts=[r[ids[i]][:2] for i in A['perm'][a:a+m]]
s=1; vals=[]
for _ in range(608):
 row=[]
 for _ in range(72):s=s*48271%2147483647;row.append(s%1009)
 vals.append(row)
def coef(i,u,v):return (vals[i][v]-vals[i][u]*pow(vals[k][u],-1,1009)*vals[k][v])%1009
x=np.array([coef(i,0,P+1) for i,j in pts]);y=np.array([[coef(j,25,26+t) for t in range(Q,Q+n)] for i,j in pts])
v=L[a:a+m,:T]@U[:T,b:b+n]+1009*1008-x[:,None]*y
assert (v>=0).all() and not (v%1009).any()
c=v//1009
def enc(a):return hex(sum(int(v)<<(10*i) for i,v in enumerate(a)))
upper = b+n < a+m
fvar = 'utape j' if upper else 'ltape i'
svar = 'usmall j' if upper else 'lsmall i'
zero_mul = 'mul_zero' if upper else 'zero_mul'
sbound = f'theorem usmall : ∀ j, utape j<2^(10*{T}) := by decide +kernel' if upper else f'theorem lsmall : ∀ i, ltape i<2^(10*{T}) := by decide +kernel'
printbound = '#print axioms usmall' if upper else '#print axioms lsmall'
def vec(a):return '#['+','.join(map(str,a))+']'
def mat(a):return vec(map(vec,a))
name=f'G29DirectTile{k}A{a}B{b}M{m}N{n}'
ns=f'Direct{k}A{a}B{b}M{m}N{n}'
head=f'''namespace RectangularH3.External.G29.{ns}
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000
'''
tail=f'end\nend RectangularH3.External.G29.{ns}\n'
(d/(name+'Numeric.lean')).write_text(f'import G29PackedRowTile\nimport G29CanonicalLowerTape{k}\nimport G29CanonicalUpperTape{k}\n'+head+f'''
def ltape (i : Fin {m}) : Nat := canonicalLowerTape{k} ⟨{a}+i.val,by omega⟩
def utape (j : Fin {n}) : Nat := canonicalUpperTape{k} ⟨{b}+j.val,by omega⟩
def digit (v i : Nat) := (v >>> (10*i)) % 1024
def l (i : Fin {m}) (t : Fin {T}) := digit (ltape i) t.val
def u (t : Fin {T}) (j : Fin {n}) := digit (utape j) t.val
def sx (i : Fin {m}) : Nat := ({vec(x)} : Array Nat)[i.val]!
def sy (i : Fin {m}) (j : Fin {n}) : Nat := ({mat(y)} : Array (Array Nat))[i.val]![j.val]!
def c (i : Fin {m}) (j : Fin {n}) : Nat := ({mat(c)} : Array (Array Nat))[i.val]![j.val]!
def pair (i : Fin {m}) : Nat × Nat := ({vec(f'({i},{j})' for i,j in pts)} : Array (Nat × Nat))[i.val]!
def ri (i : Fin {m}) : Fin 1103 := ⟨{a}+i.val,by omega⟩
def cj (j : Fin {n}) : Fin 1103 := ⟨{b}+j.val,by omega⟩
{sbound}
private theorem fit : ∀ i j, sx i*sy i j+1009*c i j < 2^31 := by decide +kernel
theorem bounds (i : Fin {m}) (j : Fin {n}) :
    (∑ t, l i t*u t j)+1009*1008 < 2^31 ∧ sx i*sy i j+1009*c i j < 2^31 := by
  refine ⟨?_, fit i j⟩
  have h : (∑ t, l i t*u t j) ≤ ∑ _ : Fin {T}, 1023*1023 := by
    apply Finset.sum_le_sum
    intro t _
    have hL : l i t < 1024 := Nat.mod_lt _ (by decide)
    have hU : u t j < 1024 := Nat.mod_lt _ (by decide)
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right h _) (by decide)
theorem exactPack :
    (∑ t, pack ((2^31:Nat)^{n}) (List.ofFn fun i => l i t) * pack (2^31) (List.ofFn (u t))) +
      1009*packRows (2^31) (fun _ : Fin {m} => fun _ : Fin {n} => 1008) =
    pack ((2^31:Nat)^{n}) (List.ofFn fun i => sx i * pack (2^31) (List.ofFn (sy i))) +
      1009*packRows (2^31) c := by decide +kernel
#print axioms exactPack
#print axioms bounds
{printbound}
'''+tail)
(d/(name+'Factors.lean')).write_text(f'import {name}Numeric\nimport G29OrdinaryNatFactors\nimport G29OrdinaryFastPoints\nimport G29PivotFixtures\nimport Mathlib.Tactic.FinCases\n'+head+f''' 
theorem pointReceipt : ∀ i,
    fastPointPair01 {k} (pivotRowPerm01 {k} (ri i)).val = pair i := by decide +kernel
theorem xReceipt : ∀ i, (crossXNat01 {k} (pair i).1)[{P}]! = sx i := by decide +kernel
private theorem yValueReceipt (i : Fin {m}) : ∀ j : Fin {n},
    normalizedNat01 {k} (pair i).2 25 (25+({Q}+j.val)+1) {337 if k==0 else 838} = sy i j := by
  fin_cases i <;> decide +kernel
theorem yReceipt (i : Fin {m}) (j : Fin {n}) :
    (crossYNat01 {k} (pair i).2)[{Q}+j.val]! = sy i j := by
  let t : Fin 46 := ⟨{Q}+j.val, by omega⟩
  exact (crossYNat01_get {k} (pair i).2 t).trans (yValueReceipt i j)
theorem lowerSupport (i : Fin {m}) :
    ltape i < 2^(10*((ri i).val+1)) ∧ digit (ltape i) (ri i).val = 1 := by
  have h : ∀ i : Fin {m}, ltape i < 2^(10*((ri i).val+1)) ∧ digit (ltape i) (ri i).val = 1 :=
    by decide +kernel
  exact h i
theorem upperSupport (j : Fin {n}) :
    utape j < 2^(10*((cj j).val+1)) ∧ digit (utape j) (cj j).val = pivotDiag01 {k} (cj j) := by
  have h : ∀ j : Fin {n}, utape j < 2^(10*((cj j).val+1)) ∧
      digit (utape j) (cj j).val = pivotDiag01 {k} (cj j) := by decide +kernel
  exact h j
#print axioms pointReceipt
#print axioms yReceipt
#print axioms lowerSupport
#print axioms upperSupport
'''+tail)
(d/(name+'Read.lean')).write_text(f'import {name}Factors\nimport G29LeadingStripCoordinates\n'+head+f'''
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem exactRead (i : Fin {m}) (j : Fin {n}) :
    leadingNatEntry01 {k} (ri i) (cj j) = sx i*sy i j%1009 := by
  have h := leading_strip_read {k} (ri i) (p:={P}) (q:={Q}) (by decide) (by decide) (by decide) j
  change _ = (crossXNat01 {k} (fastPointPair01 {k} (pivotRowPerm01 {k} (ri i)).val).1)[{P}]! *
    (crossYNat01 {k} (fastPointPair01 {k} (pivotRowPerm01 {k} (ri i)).val).2)[{Q}+j.val]! % 1009 at h
  rw [pointReceipt, xReceipt, yReceipt] at h
  exact h
#print axioms exactRead
'''+tail)
(d/(name+'Final.lean')).write_text(f'import {name}Read\n'+head+f'''
open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem physical (i : Fin {m}) (j : Fin {n}) :
    (ordinaryMatrix01 {k}).submatrix (pivotRowPerm01 {k}) Fin.castSucc (ri i) (cj j) =
      ∑ t : Fin 1103, (digit (ltape i) t.val : F01)*(digit (utape j) t.val : F01) := by
  have h := zmod_matrix_tile_of_padded_rows (B:=2^31) (p:=1009) (d:=1008) (by decide)
    l u sx sy c (fun i j => (bounds i j).1) (fun i j => (bounds i j).2) exactPack i j
  rw [leadingPermuted_readback01, exactRead, ZMod.natCast_mod, Nat.cast_mul,
    Fin.sum_univ_add (a:={T}) (b:={1103-T})]
  have htail : (∑ t : Fin {1103-T},
      (digit (ltape i) (Fin.natAdd {T} t).val : F01) *
      (digit (utape j) (Fin.natAdd {T} t).val : F01)) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hp : 2^(10*{T}) ≤ (2:Nat)^(10*({T}+t.val)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
    have hz : digit ({fvar}) (Fin.natAdd {T} t).val = 0 := by
      change ((({fvar}) >>> (10*({T}+t.val))) % 1024) = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le ({svar}) hp)]
    simp only [hz, Nat.cast_zero, {zero_mul}]
  rw [htail, add_zero]
  exact h.symm
#print axioms physical
'''+tail)
(d/(name+'Canonical.lean')).write_text(f'import {name}Final\nimport G29CanonicalTapes\nimport G29CommonFactorTiles\n'+head+f'''
open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem covered (i : Fin {m}) (j : Fin {n}) :
    LeadingTileCorrect {k} (canonicalLeadingFactors {k}) (ri i) (cj j) := by
  have hL : (canonicalLeadingFactors {k}).lowerRow (ri i) = ltape i := by rfl
  have hU : (canonicalLeadingFactors {k}).upperCol (cj j) = utape j := by rfl
  apply leading_tile_of_raw_factor_eq
  · rw [hL]
    exact (lowerSupport i).1
  · unfold PackedLeadingFactors.L
    rw [hL]
    exact (lowerSupport i).2
  · rw [hU]
    exact (upperSupport j).1
  · unfold PackedLeadingFactors.U
    rw [hU]
    exact (upperSupport j).2
  · simp only [PackedLeadingFactors.L, PackedLeadingFactors.U, hL, hU]
    exact physical i j
#print axioms covered
'''+tail)
print(name)
