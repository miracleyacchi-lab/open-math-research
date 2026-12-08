#!/usr/bin/env python3
"""Generate 85 new official-layout s28 candidates from the prior verified numeric backup.
No network, Git writes, or Lean verification. These are not the historical 85 sources.
"""
import argparse, hashlib, json, re
from pathlib import Path
BASE='Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H1.R1'
N=5488; P=5670; W=709
MSHA='3c3c6d1652601a0a5789e7c5648bdee5d262495b31b52b1a79c047a9fcbc6261'
ISHA='549fef0b813133979b54fcd0c44a940bbd61928bce8e2fd318c7c4518b3c67ff'
TEMPLATE_BLOB='269f2b80d116b860eec7c2568501a810ddab99e5'
OPTS='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
AX='Fin 7 × Fin 28 × Fin 28'; V='Fin 90 × (Fin 7 ⊕ Fin 28 ⊕ Fin 28)'
SPAN='''∃ x : Fin 90 → Fin 7 → ℂ, ∃ y : Fin 90 → Fin 28 → ℂ, ∃ z : Fin 90 → Fin 28 → ℂ,
      ∀ T : Fin 7 → Fin 28 → Fin 28 → ℂ, ∃ u : Fin 90 → Fin 7 → ℂ, ∃ v : Fin 90 → Fin 28 → ℂ,
        ∃ w : Fin 90 → Fin 28 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))'''

def req(x,msg):
    if not x:raise RuntimeError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def ns(r):return 'OMA.R_'+re.sub('[^A-Za-z0-9]','_',r)
def imp(r):return 'OMAReductions.R_'+re.sub('[^A-Za-z0-9]','_',r)
def par(s):return s.rsplit('.',1)[0]
def target(s):return ns(par(s))+'.'+s.rsplit('.',1)[1]
def ranges(a,b):return [(a+(b-a)*i//4,a+(b-a)*(i+1)//4,i+1) for i in range(4)]
def read_inputs(cert,template):
    f=json.loads((cert/'s28_factors.json').read_text()); raw=(cert/'s28_inverse.bin').read_bytes()
    req(len(f)==90 and all(len(p)==3 and 0<p[0]<128 and 0<p[1]<2**28 and 0<p[2]<2**28 for p in f),'bad factors')
    req(len(raw)==N*W and sha(raw)==ISHA,'bad inverse')
    inv=[int.from_bytes(raw[i:i+W],'little') for i in range(0,len(raw),W)]
    F=sum((x|(y<<7)|(z<<35))<<(63*t) for t,(x,y,z) in enumerate(f))
    rows=[]
    for a in range(7):
      for b in range(28):
       for c in range(28):
        row=0
        for t,(x,y,z) in enumerate(f):
            i,j,k=(x>>a)&1,(y>>b)&1,(z>>c)&1; s=63*t
            if j and k:row|=1<<(s+a)
            if i and k:row|=1<<(s+7+b)
            if i and j:row|=1<<(s+35+c)
        rows.append(row)
    req(sha(b''.join(x.to_bytes(W,'little') for x in rows))==MSHA,'bad matrix')
    cols=[0]*P
    for i,row in enumerate(rows):
        while row:
            b=row&-row;cols[b.bit_length()-1]|=1<<i;row^=b
    for i,mask in enumerate(inv):
        req(mask.bit_length()<=P,'padding');image=0
        while mask:
            b=mask&-mask;image^=cols[b.bit_length()-1];mask^=b
        req(image==1<<i,f'bad preimage {i}')
    print('EXACT_5488_PREIMAGES_VERIFIED',flush=True)
    raw=template.read_bytes();req(blob(raw)==TEMPLATE_BLOB,'wrong template')
    core=raw.decode().removeprefix('import Mathlib\n')
    for k,v in dict(M=28,M2=784,R=90,N=N,D=10977,OFFSET=35,STRIDE=63,BOUND=92610,BITS=88).items():core=core.replace('__'+k+'__',str(v))
    req(not re.search(r'__[A-Z0-9]+__',core),'template placeholder')
    return f,F,inv,core

def eq(F,idx,a='a',b='b',c='c',u='u',v='v',w='w'):
    return (f'let f : ℕ → ZMod 2 := fun j => (({hex(F)} / 2^j % 2 : ℕ) : ZMod 2)\n'
      f'    (∑ t : Fin 90, let s := 63*t.val; {u} t {a}*(f (s+7+{b}.val)*f (s+35+{c}.val)) +\n'
      f'      f (s+{a}.val)*({v} t {b}*f (s+35+{c}.val)) + f (s+{a}.val)*(f (s+7+{b}.val)*{w} t {c})) =\n'
      f'    if 784*{a}.val+28*{b}.val+{c}.val = {idx} then 1 else 0')
def hyp(F,a,b):
    return (f'∀ i : Fin {b-a}, ∃ u : Fin 90 → Fin 7 → ZMod 2, ∃ v w : Fin 90 → Fin 28 → ZMod 2,\n'
      '    ∀ a : Fin 7, ∀ b c : Fin 28,\n    '+eq(F,f'{a}+i.val'))
def tree(rs,leaf,idx,indent='  '):
    if len(rs)==1:return leaf(rs[0],indent)
    m=len(rs)//2;c=rs[m][0]
    return f'{indent}by_cases hc{c} : {idx} < {c}\n{indent}·\n'+tree(rs[:m],leaf,idx,indent+'  ')+f'{indent}·\n'+tree(rs[m:],leaf,idx,indent+'  ')
def aggregate(F,a,rs):
    idx=f'{a}+i.val'
    def branch(r,ind):
        b,e,k=r;pos=f'{idx}-{b}';ex=f'{b}+({pos})'
        q=eq(F,ex).replace('\n','\n'+ind+'  ')
        return (f'{ind}have hi : {pos} < {e-b} := by omega\n{ind}have he : {ex} = {idx} := by omega\n'
          f'{ind}obtain ⟨u,v,w,hw⟩ := h{k} ⟨{pos},hi⟩\n{ind}refine ⟨u,v,w,?_⟩\n{ind}intro a b c\n'
          f'{ind}have hh := hw a b c\n{ind}change {q} at hh\n{ind}rw [he] at hh\n{ind}exact hh\n')
    return tree(rs,branch,idx)

def matrix_expr():
    return f'''(Matrix.of (fun (q : {AX}) (j : {V}) =>
    ((match j.2 with
    | .inl i => if q.1 = i then y j.1 q.2.1 * z j.1 q.2.2 else 0
    | .inr (.inl i) => if q.2.1 = i then x j.1 q.1 * z j.1 q.2.2 else 0
    | .inr (.inr i) => if q.2.2 = i then x j.1 q.1 * y j.1 q.2.1 else 0 : ℕ) : ℤ)) : Matrix ({AX}) ({V}) ℤ)'''
def bridge(core,F):
    start=core.index('private theorem complexLift ');end=core.index('\nend OMA.TangentRadixSquare',start)
    lift=core[start:end]
    A=matrix_expr()
    return 'namespace FriedlandS28OfficialLift\nopen Finset Matrix\n\n'+lift+'\n\n'+f'''private theorem tangentEval (R : Type*) [CommRing R]
    (x : Fin 90 → Fin 7 → ℕ) (y z : Fin 90 → Fin 28 → ℕ)
    (v : ({V}) → R) (q : {AX}) :
    ({A}.map (fun z : ℤ => (z : R))).mulVec v q =
      ∑ t, (v (t,.inl q.1) * ((y t q.2.1 : R) * (z t q.2.2 : R)) +
        (x t q.1 : R) * (v (t,.inr (.inl q.2.1)) * (z t q.2.2 : R)) +
        (x t q.1 : R) * ((y t q.2.1 : R) * v (t,.inr (.inr q.2.2)))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Matrix.map_apply, Matrix.of_apply, Int.cast_natCast, Nat.cast_ite,
    Nat.cast_mul, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

'''+OPTS+f'''theorem fromRows (h : {hyp(F,0,N)}) :
    {SPAN} := by
  classical
  let rowIdx : ({AX}) ≃ Fin 5488 :=
    (Equiv.prodCongr (Equiv.refl (Fin 7)) (@finProdFinEquiv 28 28)).trans finProdFinEquiv
  have idxVal (q : {AX}) : (rowIdx q).val = 784*q.1.val+28*q.2.1.val+q.2.2.val := by
    rcases q with ⟨i,j,k⟩
    change k.val+28*j.val+784*i.val = 784*i.val+28*j.val+k.val
    omega
  let f : ℕ → ℕ := fun j => ({hex(F)} : ℕ) / 2^j % 2
  let x : Fin 90 → Fin 7 → ℕ := fun t i => f (63*t.val+i.val)
  let y : Fin 90 → Fin 28 → ℕ := fun t j => f (63*t.val+7+j.val)
  let z : Fin 90 → Fin 28 → ℕ := fun t k => f (63*t.val+35+k.val)
  let A := {A}
  have hexists (q : {AX}) := h (rowIdx q)
  choose u v w hw using hexists
  let B (q : {AX}) (j : {V}) : ZMod 2 :=
    match j.2 with
    | .inl i => u q j.1 i
    | .inr (.inl i) => v q j.1 i
    | .inr (.inr i) => w q j.1 i
  have modEq (q q' : {AX}) :
      (A.map (fun z : ℤ => (z : ZMod 2))).mulVec (B q) q' = if q' = q then 1 else 0 := by
    have hh := hw q q'.1 q'.2.1 q'.2.2
    change {eq(F,'0+(rowIdx q).val',"q'.1","q'.2.1","q'.2.2",'(u q)','(v q)','(w q)').replace(chr(10),chr(10)+'    ')} at hh
    have hidx : (784*q'.1.val+28*q'.2.1.val+q'.2.2.val = 0+(rowIdx q).val) ↔ q'=q := by
      constructor
      · intro he
        apply rowIdx.injective
        apply Fin.ext
        exact (idxVal q').trans (by simpa only [zero_add] using he)
      · intro he
        subst q'
        rw [zero_add, idxVal]
    rw [hidx] at hh
    dsimp only [A]
    rw [tangentEval]
    exact hh
  have hs := complexLift A B modEq
  refine ⟨fun t i => (x t i : ℂ), fun t j => (y t j : ℂ), fun t k => (z t k : ℂ), ?_⟩
  intro T
  obtain ⟨v,hv⟩ := hs (fun q => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => v (t,.inl i), fun t j => v (t,.inr (.inl j)), fun t k => v (t,.inr (.inr k)), ?_⟩
  intro i j k
  have hh := congrFun hv (i,j,k)
  dsimp only [A] at hh
  rw [tangentEval] at hh
  exact hh.symm
end FriedlandS28OfficialLift
\n'''

def arr(name,values):
    return OPTS+f'private def {name} : Array ℕ := #[\n'+',\n'.join('  '+hex(int(format(v,'b'),8)) for v in values)+'\n]\n\n'
def make_leaf(step,a,b,F,f,inv,core,k):
    loc=f'FriedlandS28OfficialLeaf{k:02d}'
    # Core is in each proof, so no unsupported custom import is needed.
    text=f'import {imp(par(step))}\nimport Mathlib\n'+core.replace('OMA.TangentRadixSquare',loc)+'\n'
    text+=f'namespace {loc}\n\n'
    for name,vals in zip('XYZ',zip(*f)):
        text+=arr(name+'words',vals)+f'private def {name} : Words := fun i => {name}words[i]!\n\n'
    text+=arr('inverse',inv[a:b]);text+=f'private def fixed (j : ℕ) : ℕ := ({hex(F)} : ℕ) / 2^j % 2\n\n'
    for name,axis,n,off in [('X','x',7,''),('Y','y',28,'+7'),('Z','z',28,'+35')]:
        text+=OPTS+f'private theorem fixed{name} : ∀ (t : Fin 90) (i : Fin {n}), {axis}At {name} t i = fixed (63*t.val{off}+i.val) := by\n  decide +kernel\n\n'
    text+=f'private def check (i : ℕ) : Prop := verified (fastProduct X Y Z inverse[i]! 90) ({a}+i)\n\n'
    rs=[(s,min(b-a,s+4),s) for s in range(0,b-a,4)]
    for s,e,_ in rs:text+=OPTS+f'private theorem group{s} : ∀ i : Fin {e-s}, check ({s}+i.val) := by\n  unfold check verified\n  decide +kernel\n\n'
    def one(r,ind):
        s,e,_=r
        return (f'{ind}have hi : i.val-{s} < {e-s} := by omega\n{ind}have he : {s}+(i.val-{s})=i.val := by omega\n'
         f'{ind}have hh := group{s} ⟨i.val-{s},hi⟩\n{ind}change check ({s}+(i.val-{s})) at hh\n{ind}rw [he] at hh\n{ind}exact hh\n')
    text+=OPTS+f'private theorem allChecks (i : Fin {b-a}) : check i.val := by\n'+tree(rs,one,'i.val')+'\n'
    text+=OPTS+f'''theorem solve : {hyp(F,a,b)} := by
  intro i
  let word : ℕ := inverse[i.val]!
  refine ⟨fun t j => (uAt word t j : ZMod 2), fun t j => (vAt word t j : ZMod 2),
    fun t j => (wAt word t j : ZMod 2), ?_⟩
  intro a b c
  let r : Fin 5488 := ⟨{a}+i.val, by omega⟩
  have hr : verified (fastProduct X Y Z word 90) r.val := allChecks i
  have hh := modularBasis X Y Z r word hr (a,b,c)
  have hi : rowIndex (a,b,c) = r ↔ 784*a.val+28*b.val+c.val = {a}+i.val := by
    constructor
    · intro he
      have eqv := congrArg Fin.val he
      rw [rowIndex_val] at eqv
      exact eqv
    · intro he
      apply Fin.ext
      rw [rowIndex_val]
      exact he
  rw [hi] at hh
  simpa only [coefficients, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, fixedX, fixedY, fixedZ,
    fixed, mul_assoc] using hh

end {loc}

theorem OMA.solution : {target(step)} := by
  exact {loc}.solve
'''
    return text

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--certificates',type=Path,required=True);p.add_argument('--template',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    root=a.out.resolve()
    req(not any((d/'.git').exists() for d in (root,*root.parents)),'output must be outside a Git checkout');a.out.mkdir(parents=True,exist_ok=True)
    f,F,inv,core=read_inputs(a.certificates,a.template);recs=[]
    def save(path,text,kind,start,end,dep,**extra):
        data=text.encode();req(len(data)<=512*1024,'oversize '+path);req('"' not in text,'double quote in source '+path);req(not re.search(r'(?m)^\s*#(?:check|eval|print|reduce|synth)\b',text),'diagnostic command')
        q=a.out/path;q.parent.mkdir(parents=True,exist_ok=True)
        if q.exists():req(q.read_bytes()==data,'different existing source '+path)
        else:q.write_bytes(data)
        recs.append(dict(file=path,kind=kind,bytes=len(data),sha256=sha(data),git_blob=blob(data),row_start=start,row_end=end,prerequisite=dep,lean='NOT_RUN',**extra))
    def red(step,start,end,top=False):
        rid=step+'.R1';rs=ranges(start,end);hs=[hyp(F,s,e) for s,e,k in rs]
        txt=f'import {imp(par(step))}\nimport Mathlib\n\n/- Fixed-factor basis rows; all children use the same literal integer. -/\n\n'
        if top:txt+=bridge(core,F)
        txt+=f'namespace {ns(rid)}\n\n'+''.join(f'def H{k} : Prop :=\n  {h}\n\n' for h,(_,_,k) in zip(hs,rs))
        txt+=OPTS+f'theorem main : H1 → H2 → H3 → H4 → {target(step)} := by\n  intro h1 h2 h3 h4\n'
        if top:txt+='  apply FriedlandS28OfficialLift.fromRows\n'
        txt+='  intro i\n'+aggregate(F,start,rs)+f'\nend {ns(rid)}\n'
        save('reductions/'+rid+'.lean',txt,'reduction',start,end,'reductions/'+par(step)+'.lean',hypothesis_characters=[len(h) for h in hs])
        return [(rid+f'.H{k}',s,e) for s,e,k in rs]
    level=red(BASE+'.H3',0,N,True)
    for _ in range(2):level=[ch for st,s,e in level for ch in red(st,s,e)]
    req(len(level)==64 and [i for _,s,e in level for i in range(s,e)]==list(range(N)),'partition')
    for k,(st,s,e) in enumerate(level):save('proofs/'+st+'.lean',make_leaf(st,s,e,F,f,inv,core,k),'proof',s,e,'reductions/'+par(st)+'.lean')
    req(len(recs)==85,'count');m=dict(scope='new source candidates; not official lint/Lean checked; not old source identities',matrix_sha256=MSHA,inverse_sha256=ISHA,files=recs,total_bytes=sum(r['bytes'] for r in recs),max_bytes=max(r['bytes'] for r in recs),max_hypothesis_characters=max(max(r.get('hypothesis_characters',[0])) for r in recs),missing=['b10','b28','b85','archived seven prerequisite/candidate files','official lint and Lean','PR'])
    q=a.out/'candidate_manifest.json';data=json.dumps(m,indent=2)+'\n'
    if q.exists():req(q.read_text()==data,'manifest differs')
    else:q.write_text(data)
    print(json.dumps({k:v for k,v in m.items() if k!='files'},indent=2),flush=True)

if __name__=='__main__':main()
