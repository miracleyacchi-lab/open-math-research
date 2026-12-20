from pathlib import Path
special={**{594+t:(9+t,9+t) for t in range(5)},363:(14,14),364:(15,15)}
cross={(9,9+t):(594,594+t) for t in range(1,5)}
cross.update({(9+t,9):(594+t,594) for t in range(1,5)})
cross[14,15]=(363,364)
free=[(u,v) for u in range(9,25) for v in range(9,47) if (u,v) not in cross and (u,v) not in special.values()]
rest=[i for i in range(599) if i not in special];assert len(free)==len(rest)==592
marks=special|dict(zip(rest,free))|{599+i:(i,i) for i in range(9)}; inv={p:i for i,p in marks.items() if i<599}
rows=[((u,608+v) if False else (599+u,608+v) if u<9 else (608+u,599+v) if v<9 else cross.get((u,v)) or (inv[u,v],inv[u,v])) for u in range(25) for v in range(47)]
arr=lambda vals:'#['+','.join(map(str,vals))+']'
head='''import G29Block01PhysicalRows
namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
'''
defs=''
for n,ls in [('mux',[marks[i][0] for i in range(608)]),('muy',[marks[i][1] for i in range(608)]),('rix',[p[0] for p in rows]),('riy',[p[1] for p in rows])]:
 b={'mux':25,'muy':47,'rix':633,'riy':655}[n]
 packed=sum(v << (10*i) for i,v in enumerate(ls))
 defs+=f'def {n}Data : Nat := {hex(packed)}\ndef {n} (i : Fin {len(ls)}) := (({n}Data >>> (10*i.val)) % 1024) % {b}\n' 
src='''
theorem mux_lt : ∀ i, mux i < 25 := fun i => Nat.mod_lt _ (by decide)
theorem muy_lt : ∀ i, muy i < 47 := fun i => Nat.mod_lt _ (by decide)
theorem rix_lt : ∀ i, rix i < 633 := fun i => Nat.mod_lt _ (by decide)
theorem riy_lt : ∀ i, riy i < 655 := fun i => Nat.mod_lt _ (by decide)

def decX (n : Nat) (h : n < 633) : Fin 608 ⊕ Fin 25 :=
  if h' : n < 608 then .inl ⟨n,h'⟩ else .inr ⟨n-608,by omega⟩
def decY (n : Nat) (h : n < 655) : Fin 608 ⊕ Fin 47 :=
  if h' : n < 608 then .inl ⟨n,h'⟩ else .inr ⟨n-608,by omega⟩

def px (i : Fin 608) : Fin 25 := ⟨mux i,mux_lt i⟩
def py (i : Fin 608) : Fin 47 := ⟨muy i,muy_lt i⟩
def x74 : ListOf 608 25 := axis ∘ px
def y74 : ListOf 608 47 := axis ∘ py

def keyX (i : Fin 1175) := decX (rix i) (rix_lt i)
def keyY (i : Fin 1175) := decY (riy i) (riy_lt i)
def rows74 (i : Fin 1175) : WideRow 608 25 47 75 := ((keyX i,keyY i),axis 74)
def coordX (i : Fin 1175) : Fin 25 := ⟨i.val / 47,by have := i.isLt; omega⟩
def coordY (i : Fin 1175) : Fin 47 := ⟨i.val % 47,Nat.mod_lt _ (by decide)⟩
theorem keyX_read : ∀ i, Sum.elim px id (keyX i) = coordX i := by decide +kernel
theorem keyY_read : ∀ i, Sum.elim py id (keyY i) = coordY i := by decide +kernel
theorem factorX (i : Fin 1175) : valAt x74 (keyX i) = axis (coordX i) := by
  rw [← keyX_read i]
  cases h : keyX i <;> rfl
theorem factorY (i : Fin 1175) : valAt y74 (keyY i) = axis (coordY i) := by
  rw [← keyY_read i]
  cases h : keyY i <;> rfl

#print axioms keyX_read
#print axioms keyY_read
#print axioms factorX
#print axioms factorY
end
end RectangularH3.External.G29
'''
Path('/tmp/h3-conn/src/G29Singleton74Rows.lean').write_text(head+defs+src)
