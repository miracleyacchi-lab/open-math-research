import re,pathlib
D=pathlib.Path(".")
for key in (14,15):
 for typ,A,C,na,nb,baseC in [('JV','Jnat','Vnat',8,24,1048576),('FW','Fnat','Wnat',14,39,1024)]:
  old=D/f'QRFixedKey{key}Packed{typ}V2_2039.lean'
  s=old.read_text()
  s=s.replace(f'import QRFixedKey{key}PackedRawV1_2039',f'import QRFixedKey{key}PackedRawV1_2039\nimport QRFastPackedReadsV1_2039')
  if typ=='JV': s=s.replace('1046529','1048575')
  q=typ+'Pack'
  def new(name,repl):
   global s
   s,n=re.subn(r'^theorem '+q+name+r' : .*? := by decide \+kernel$',repl,s,flags=re.M)
   assert n==1,(key,typ,name,n)
  new('right',f'''theorem {q}rightRaw : ∀ i : Fin {nb}, spreadDigits {baseC} 1099511627776 112 ({C}Data[i.val]!)={q}PC i := by decide +kernel
theorem {q}right : ∀ (i : Fin {nb}) (j : Fin 112), radixDigit 1099511627776 ({q}PC i) j = {C} i j := by
  intro i j
  have hb : ∀ i : Fin {nb}, {q}PC i < 1099511627776^112 := by decide +kernel
  exact spread_read2039 (by decide) (by decide) (hb i) ({q}rightRaw i) j''')
  new('capA',f'theorem {q}capA : ∀ (i : Fin {na}) (j : Fin {nb}), {A} i j ≤ 1023 := fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1024))')
  new('capC',f'theorem {q}capC : ∀ (i : Fin {nb}) (j : Fin 112), {C} i j ≤ {baseC-1} := fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < {baseC}))')
  new('out',f'''theorem {q}outRaw : ∀ i : Fin {na}, residueSpread2039 1099511627776 1024 1009 112 ({q}PD i)={typ}natData[i.val]! := by decide +kernel
theorem {q}outCap : ∀ i : Fin {na}, {typ}natData[i.val]! < 1024^112 := by decide +kernel
theorem {q}out : ∀ (i : Fin {na}) (j : Fin 112), radixDigit 1099511627776 ({q}PD i) j%1009={typ}nat i j := by
  intro i j
  exact residue_read2039 (by decide) (by decide) ({q}outCap i) ({q}outRaw i) j''')
  # Check row dot product using original low radix, not repeated exponentiation.
  pat=r'^theorem '+q+r'testPart(\d+) : (∀ \(i : Fin \d+\)), \(∑ u : Fin \d+, '+A+r' (\(⟨i.val\+\d+, by omega⟩ : Fin \d+\)) u \* '+q+r'PC u\)='+q+r'PD \3 := by decide \+kernel$'
  def dot(m):
   off,bind,i=m.groups()
   return f'''theorem {q}testPartRaw{off} : {bind}, packedRowDot 1024 {nb} ({A}Data[{i}.val]!) {q}PC = {q}PD {i} := by decide +kernel
theorem {q}testPart{off} : {bind}, (∑ u : Fin {nb}, {A} {i} u * {q}PC u)={q}PD {i} := by
  intro i
  exact (packedRowDot_eq_sum 1024 {nb} ({A}Data[{i}.val]!) {q}PC).symm.trans ({q}testPartRaw{off} i)'''
  s,n=re.subn(pat,dot,s,flags=re.M); assert n==(na+3)//4,(key,typ,n)
  p=D/f'QRFixedKey{key}Packed{typ}V3_2039.lean';assert not p.exists();p.write_text(s)
  t=D/f'QRFixedKey{key}Packed{typ}V3_2039Type.lean';t.write_text((D/f'QRFixedKey{key}Packed{typ}V2_2039Type.lean').read_text().replace('V2_','V3_'))
