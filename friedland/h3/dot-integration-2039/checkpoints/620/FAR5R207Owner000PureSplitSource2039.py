#!/usr/bin/env python3
"""SOURCE ONLY first dedicated-only owner changed pure-read path. True
original selected arm matrix and packed old products same, no rank or
product computation, preserve original source. Generic read can later
be specialized to remaining owners after actual acceptance."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,re

def h(p):return sha256(Path(p).read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('pruned',type=Path);p.add_argument('packed',type=Path);p.add_argument('fresh',type=Path);a=p.parse_args()
    if os.environ.get('H3_R207_OWNER000_PURE_SOURCE_APPROVED')!='1':raise SystemExit('explicit parent source permission')
    orig=a.pruned/'R5ActualR207Owner0002039.lean'
    assert h(orig)=='42bbf855e2f09a720f7df3860c08bb20c00db9d0e8e2ec6c40c3958aca3964b7'
    M=json.loads((a.packed/'manifest.json').read_text());assert M['key']==[13,21,100,207,66]
    meta=next(x for x in M['products'] if x['name']=='owner000Projected');prod=a.packed/meta['source'];assert h(prod)==meta['sourceSHA']
    a.fresh.mkdir(exist_ok=False)
    s=orig.read_text();ls=s.splitlines()
    cl=next(x for x in ls if x.startswith('def Owner000Sel '))
    z=re.fullmatch(r'def Owner000Sel : IndexEmbeddingData2039 := ⟨(\#\[[^\]]*\]),(\#\[[^\]]*\])⟩',cl);assert z
    f,b=z.groups();assert json.loads(f[1:])==M['ownerCharts'][0]['rows']
    left=next(l for l in prod.read_text().splitlines() if l.strip().startswith('left:=')).strip().split(':=',1)[1]
    NS='FACombo.R5.R5ActualR2072039'
    def mod(n):return 'R5ActualR207Owner000'+n+'2039'
    def write(n,x):(a.fresh/(n+'.lean')).write_text('\n'.join(x)+'\n')
    foot=['end '+NS,'']
    write(mod('PureData'),['import R5ActualR207PureRadialData2039','namespace '+NS,
       'def Owner000SelForward : Array Nat := '+f,'def Owner000SelBackward : Array Nat := '+b,
       'def Owner000LeftPack : Array Nat := '+left,
       '''/-- True original physical selected-arm coefficients, before
field cast. No projected rank or arbitrary matrix is substituted.
Rows <13 are the first factor arms; all others the second. -/
def Owner000Nat (i:Fin 32) (j:Fin 132) : Nat :=
  let r:=Owner000SelForward[i.val]!
  let u:=cellForward[j.val]!%13
  let v:=cellForward[j.val]!/13
  (if r<13 then
      if u=r then (Yrows[0]!)[v]! else 0
   else
      if v=r-13 then (Xrows[0]!)[u]! else 0)%1000003

theorem Owner000SelBound (i:Fin 32) : Owner000SelForward[i.val]!<34 := by
  have h:∀i:Fin 32,Owner000SelForward[i.val]!<34:=by decide +kernel
  exact h i

theorem Owner000SelInverse : ∀i:Fin 32,Owner000SelBackward[Owner000SelForward[i.val]!]! = i.val := by decide +kernel
#print axioms Owner000SelBound
#print axioms Owner000SelInverse''']+foot)
    chunks=[]
    for lo in range(0,32,6):
        c=min(6,32-lo);N=f'PureChunk{lo:02d}';chunks.append((N,lo,c))
        write(mod(N),['import '+mod('PureData'),'namespace '+NS,
          f'def ownerRow{lo:02d} (i:Fin {c}):Fin 32:=⟨{lo}+i.val,by have h:=i.isLt;omega⟩',
          f'theorem ownerWidth{lo:02d} : ∀i:Fin {c},Owner000LeftPack[(ownerRow{lo:02d} i).val]!<1000003^132 := by decide +kernel',
          f'theorem ownerRead{lo:02d} : ∀i:Fin {c},pureEncode207 1000003 132 (Owner000Nat (ownerRow{lo:02d} i))=Owner000LeftPack[(ownerRow{lo:02d} i).val]! := by decide +kernel',
          f'#print axioms ownerWidth{lo:02d}',f'#print axioms ownerRead{lo:02d}']+foot)
    S=['import '+mod(N) for N,_,_ in chunks]+['namespace '+NS]
    for name,typ,ch in [('Owner000PureWidth','∀i:Fin 32,Owner000LeftPack[i.val]!<1000003^132','ownerWidth'),
                        ('Owner000PureRead','∀i:Fin 32,pureEncode207 1000003 132 (Owner000Nat i)=Owner000LeftPack[i.val]!','ownerRead')]:
        S += [f'theorem {name} : {typ} := by','  intro i']
        for N,lo,c in chunks:
            if lo+c<32:S += [f'  by_cases hr:i.val<{lo+c}',
                  f'  · let j:Fin {c}:=⟨i.val-{lo},by omega⟩',
                  f'    have he:ownerRow{lo:02d} j=i:=Fin.ext (by dsimp [ownerRow{lo:02d},j];omega)',
                  f'    simpa only [he] using {ch}{lo:02d} j']
            else:S += [f'  let j:Fin {c}:=⟨i.val-{lo},by have h:=i.isLt;omega⟩',
                  f'  have he:ownerRow{lo:02d} j=i:=Fin.ext (by dsimp [ownerRow{lo:02d},j];omega)',
                  f'  simpa only [he] using {ch}{lo:02d} j']
        S+=['#print axioms '+name]
    write(mod('PureValid'),S+foot)
    s=s.replace('import R5ActualR207Radial2039\n','import R5ActualR207Radial2039\nimport '+mod('PureValid')+'\n')
    s=s.replace(cl,'def Owner000Sel : IndexEmbeddingData2039 := ⟨Owner000SelForward,Owner000SelBackward⟩')
    s=s.replace('theorem Owner000Sel_ok : Owner000Sel.valid 32 34 := by decide +kernel',
                'theorem Owner000Sel_ok : Owner000Sel.valid 32 34 := ⟨Owner000SelBound,Owner000SelInverse⟩')
    old='''theorem Owner000PhysicalRead : Owner000Physical=R5Packedr207_owner000Projected2039.data.L 32 132 1000003 := by
  apply actualZModMatrixRead2039
  · decide +kernel
  · decide +kernel'''
    assert s.count(old)==1
    new='''theorem Owner000Nat_eq :
    Owner000Physical=natRectMatrix 1000003 Owner000Nat := by
  ext i j
  let c:=markData.cells (.inl j)
  have ha:c.2.val=cellForward[j.val]!%13:=rfl
  have hb:c.1.val=cellForward[j.val]!/13:=rfl
  let row:Fin 34:=Owner000Sel.embedding 32 34 Owner000Sel_ok i
  have hre : finSumFinEquiv (Owner000Selection i)=row :=
    finSumFinEquiv.apply_symm_apply row
  have hr : (finSumFinEquiv (Owner000Selection i)).val=Owner000SelForward[i.val]!:=
    congrArg Fin.val hre
  change armRows (castX (p:=1000003) markData.X) (castY (p:=1000003) markData.Y)
    (markData.active 0) (Owner000Selection i) c=((Owner000Nat i j:Nat):ZMod 1000003)
  cases h:Owner000Selection i with
  | inl u =>
    have hu:u.val=Owner000SelForward[i.val]!:=by rw [h] at hr;exact hr
    have hl:Owner000SelForward[i.val]!<13:=by rw [←hu];exact u.isLt
    change (if c.2=u then (markData.Y (markData.active 0) c.1:ZMod 1000003) else 0)=_
    by_cases e:c.2=u
    · have en:cellForward[j.val]!%13=Owner000SelForward[i.val]!:=by rw [←ha,←hu,e]
      rw [if_pos e,markData.activeY_read]
      simp [Owner000Nat,hl,en,ZMod.natCast_mod,markData,hb]
    · have en:cellForward[j.val]!%13≠Owner000SelForward[i.val]!:=by
        intro he
        apply e
        exact Fin.ext (ha.trans (he.trans hu.symm))
      rw [if_neg e]
      simp [Owner000Nat,hl,en]
  | inr v =>
    have hv:13+v.val=Owner000SelForward[i.val]!:=by rw [h] at hr;exact hr
    have hl:¬Owner000SelForward[i.val]!<13:=by omega
    have hsub:Owner000SelForward[i.val]!-13=v.val:=by omega
    change (if c.1=v then (markData.X (markData.active 0) c.2:ZMod 1000003) else 0)=_
    by_cases e:c.1=v
    · have en:cellForward[j.val]!/13=Owner000SelForward[i.val]!-13:=by rw [←hb,hsub,e]
      rw [if_pos e,markData.activeX_read]
      simp [Owner000Nat,hl,en,ZMod.natCast_mod,markData,ha]
    · have en:cellForward[j.val]!/13≠Owner000SelForward[i.val]!-13:=by
        intro he
        apply e
        exact Fin.ext (hb.trans (he.trans hsub))
      rw [if_neg e]
      simp [Owner000Nat,hl,en]

theorem Owner000LeftPack_eq : Owner000LeftPack=R5Packedr207_owner000Projected2039.data.left:=rfl

theorem Owner000PhysicalRead : Owner000Physical=R5Packedr207_owner000Projected2039.data.L 32 132 1000003 := by
  rw [Owner000Nat_eq]
  apply actualNatMatrixRead2039 (by decide)
  · intro i j
    exact Nat.mod_lt _ (by decide)
  · intro i
    rw [←Owner000LeftPack_eq]
    exact Owner000PureWidth i
  · intro i
    rw [←Owner000LeftPack_eq,←pureEncode_eq]
    exact Owner000PureRead i'''
    s=s.replace(old,new)
    # same exact literal arrays; use reflexive equality instead of
    # re-evaluating all packed columns in the geometry environment.
    s=s.replace('have he:Fpack=R5Packedr207_owner000Projected2039.data.right:=by decide +kernel','have he:Fpack=R5Packedr207_owner000Projected2039.data.right:=rfl')
    s=s.replace('have he:R5Packedr207_owner000DedicatedPaperA2039.data.right=R5Packedr207_owner000Projected2039.data.rem:=by decide +kernel','have he:R5Packedr207_owner000DedicatedPaperA2039.data.right=R5Packedr207_owner000Projected2039.data.rem:=rfl')
    (a.fresh/'R5ActualR207Owner0002039.lean').write_text(s)
    (a.fresh/'manifest.json').write_text(json.dumps({'status':'SOURCE ONLY pure owner000 true selected physical arm read and same accepted original product consumers. No rank/product calculation. Dedicated-only no RREF.','prunedSHA':h(orig),'projectedSourceSHA':h(prod),'modules':{f.name:h(f) for f in a.fresh.glob('*.lean')}},indent=2)+'\n')
if __name__=='__main__':main()
