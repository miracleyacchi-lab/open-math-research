from pathlib import Path
import sys,re,hashlib
root=Path(sys.argv[1]); width=int(sys.argv[2]); offset=int(sys.argv[3]); out=Path(sys.argv[4])
assert 1<=width<=5 and offset//10==(offset+width-1)//10
suf=f'{offset}W{width}1312'
d=root/'h3-band-window0/src'
p=root/'h3-band-1248/BandPilotWin0C9Tile01248.lean'
def data(path,k):
    t=path.read_text()
    if k=='c9': m=re.search(r'Array Nat\)\.getD',t); m=re.search(r'#\[([\d,\s]+)\]',t)
    else: m=re.search(fr'def {k}\s*:[^\n]*?#\[([\d,\s]+)\]',t)
    return list(map(int,m[1].split(',')))
P=1009; B=2**26
kpath=d/'BandWindow0PhysicalData.lean'; apath=d/'BandWindow0ExactData.lean'
K=data(kpath,f'win0Kwords{offset//10}'); C=data(p,'c9')
A=data(apath,'win0AWords')[270+offset:270+offset+width]
W=[[K[10*i+j%10]*[673,894,825][j//10]%P for j in range(offset,offset+width)] for i in range(34)]
dot=[sum(C[i]*W[i][j] for i in range(34)) for j in range(width)]
assert [x%P for x in dot]==A
q=[x//P for x in dot]
arr=lambda x:'#['+','.join(map(str,x))+']'
flat=arr(sum(W,[]))
header='''namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
'''
for part in range(2):
 m=f'BandCWGrid{suf}P{part}'
 s=f'import BandPilotWin0C9TapeJoined1248\nimport G29PackedProductRow\n'+header
 if not part:
  s+=f'''def cwCol{suf} (j : Fin {width}) : Fin 30 := ⟨{offset}+j.val, by omega⟩
def cwW{suf} (i : Fin 34) (j : Fin {width}) : Nat :=
    ({flat} : Array Nat).getD (i.val*{width}+j.val) 0
'''
 else:
  s=s.replace('import BandPilotWin0C9TapeJoined1248\nimport G29PackedProductRow',f'import BandCWGrid{suf}P0')
 s+=f'''theorem cwW_physical{suf}P{part} (i : Fin 17) (j : Fin {width}) :
    win0WSmall (⟨{17*part}+i.val, by omega⟩ : Fin 34) (cwCol{suf} j) =
      (cwW{suf} ⟨{17*part}+i.val, by omega⟩ j : ZMod 1009) := by
  fin_cases i <;> fin_cases j <;> rfl
#print axioms cwW_physical{suf}P{part}
end RectangularH3.LowDeficit.BAND
'''
 (out/f'{m}.lean').write_text(s)
m=f'BandCWActual{suf}'
s=f'import BandCWGrid{suf}P1\n'+header
s+=f'''
private def c (i : Fin 34) : Nat := ({arr(C)} : Array Nat).getD i.val 0
private def r (j : Fin {width}) : Nat := ({arr(A)} : Array Nat).getD j.val 0
private def q (j : Fin {width}) : Nat := ({arr(q)} : Array Nat).getD j.val 0
private theorem hc (i : Fin 34) : win0CRead 9 i = (c i : ZMod 1009) :=
  win0_C9_actual_tape1248 i
private theorem hw (i : Fin 34) (j : Fin {width}) :
    win0WSmall i (cwCol{suf} j) = (cwW{suf} i j : ZMod 1009) := by
  by_cases h : i.val < 17
  · have he : (⟨0+i.val, by omega⟩ : Fin 34) = i := Fin.ext (Nat.zero_add _)
    simpa only [he] using cwW_physical{suf}P0 ⟨i.val,h⟩ j
  · let k : Fin 17 := ⟨i.val-17,by omega⟩
    have he : (⟨17+k.val, by omega⟩ : Fin 34) = i := Fin.ext (by change 17+(i.val-17)=i.val; omega)
    simpa only [he] using cwW_physical{suf}P1 k j

private theorem hcheck :
    (∑ i : Fin 34, c i * pack (2^26) (List.ofFn (cwW{suf} i))) =
      pack (2^26) (List.ofFn r) + 1009 * pack (2^26) (List.ofFn q) := by
  rw [← List.sum_ofFn]
  decide +kernel

theorem cw_physical_9_{suf} (j : Fin {width}) :
    win0Physical win0K 9 (cwCol{suf} j) = win0A 9 (cwCol{suf} j) := by
  have hcB : ∀ i : Fin 34, c i < 1009 := by decide +kernel
  have hwB : ∀ i : Fin 34, ∀ k : Fin {width}, cwW{suf} i k < 1009 := by decide +kernel
  have hr : ∀ k, r k < 1009 := by decide +kernel
  have hq : ∀ k, r k + 1009 * q k < 2^26 := by decide +kernel
  have hs (k : Fin {width}) : (∑ i : Fin 34, c i * cwW{suf} i k) < 2^26 := by
    calc
      _ ≤ ∑ _i : Fin 34, 1009*1009 :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt (hcB i)) (Nat.le_of_lt (hwB i k))
      _ < _ := by simp
  rw [win0_physical_factor,Matrix.mul_apply]
  simp only [hc,hw]
  calc
    _ = (r j : ZMod 1009) :=
      zmod_product_row_of_exact_pack (B:=2^26) (p:=1009) (by decide)
        c cwW{suf} r q hs hr hq hcheck j
    _ = win0A 9 (cwCol{suf} j) := by fin_cases j <;> rfl

#print axioms cw_physical_9_{suf}
end RectangularH3.LowDeficit.BAND
'''
(out/f'{m}.lean').write_text(s)
