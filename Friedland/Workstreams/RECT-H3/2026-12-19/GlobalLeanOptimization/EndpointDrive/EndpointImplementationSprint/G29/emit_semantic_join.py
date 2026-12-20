"""Emit semantic leaves, boundary-checked binary joins and eight rank consumers.
A staged file is not evidence of elaboration. Nothing here inserts extra axioms."""
import argparse,hashlib,json
from pathlib import Path
def enc(xs,bits):
    assert all(0<=v<1<<bits for v in xs)
    return hex(sum(v<<(bits*i) for i,v in enumerate(xs)))
def write(d,n,c):
    p=d/(n+'.lean')
    target=(c.strip()+'\n').encode()
    receipt=d.parent/'log'/(n+'.accepted')
    if receipt.is_file():
        assert p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest()==receipt.read_text().strip()
        if p.read_bytes()!=target:
            raise ValueError(f'{n}: refusing to modify accepted source')
    elif not p.is_file() or p.read_bytes()!=target:
        p.write_bytes(target)
    return n
def header(imports,ns):
    return '\n'.join('import '+i for i in imports)+f'''
namespace {ns}
open RectangularH3.Krylov Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 12000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 5000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
'''
def poly_data(d,lab,src,anchor):
    a=d['block']
    n=d['n']
    # Exact nonnegative coefficient convolution for the packed witness.
    import numpy as np
    A=lambda k:np.array(d[k],dtype='int64')
    p,q,u,v,s=map(A,['P','Q','U','V','moments'])
    pd=np.pad(p,(0,2*n-len(p)))
    raw=np.convolve(q,s)[:2*n];assert np.all(raw%1009==pd)
    cp=((raw-pd)//1009).tolist()
    uq=np.convolve(u,q);vp=np.convolve(v,p)
    r=max(len(uq),len(vp))
    bz=np.pad(uq,(0,r-len(uq)))+np.pad(vp,(0,r-len(vp)))
    bz[0]-=1;assert np.all(bz%1009==0)
    cb=(bz//1009).tolist()
    assert max(cp+cb)<2**24
    name=f'G29PolyData{lab}';bs=f'Small{a[0]}{a[1]}.Bank{d["bank"]}'
    out=header(['G29PolyTapeFinish','G29KrylovWindowJoin','G29Small'+f'{a[0]}{a[1]}Words{d["bank"]}All'],f'RectangularH3.Krylov.{name}')
    out+=f'open RectangularH3.External.G29.{bs}\n'
    out+=f'abbrev physical := exactScaled\nabbrev blockN : ℕ := {n}\n'
    for label,data in [('p',p.tolist()),('q',q.tolist()),('u',u.tolist()),('v',v.tolist()),('s',s.tolist()),('cp',cp),('cb',cb)]:
        out+=f'def {label}Packed : Nat := {enc(data,40)}\n'
    out+=f'def vTape10 : Nat := {enc(d["v"],10)}\n'
    out+=f'''def uVec (j : Fin remain) : ZMod 1009 := RectangularH3.Krylov.{anchor}.getObs j.val
def vVec (j : Fin remain) : ZMod 1009 := ((vTape10 >>> (10*j.val)) % 1024 : ℕ)
def scalar (t : ℕ) : ZMod 1009 := tapeMom40 sPacked t

theorem observer_coefficient_bounds : ∀ i : Fin remain, RectangularH3.Krylov.{anchor}.getObs i.val≤1008 := by decide +kernel

theorem det_of_all_exact_moments
    (h : ∀ k<2*blockN, scalar k=moments physical uVec vVec k) : physical.det ≠ 0 := by
  apply det_of_krylov_tapes40 physical uVec vVec pPacked qPacked uPacked vPacked sPacked cpPacked cbPacked
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
'''
    for label,limit,length in [('p',1008,n),('q',1008,n+1),('u',1008,n),('v',1008,n),('s',1008,2*n),('cp',2**24-1,2*n),('cb',2**24-1,2*n)]:
        out+=f'  · exact (show ∀ j : Fin {length}, digit (2^40) {label}Packed j.val≤{limit} from by decide +kernel) ⟨i,hi⟩\n'
    out+='#print axioms det_of_all_exact_moments\nend\nend RectangularH3.Krylov.'+name+'\n'
    return write(src,name,out)
def leaf(src,d,r,poly,anchor):
    m=r['module']; lab=r['residue']; b0,b1=d['block'];bank=d['bank']; lo=r['start']; ell=r['steps']; hi=lo+ell
    ns=f'RectangularH3.Krylov.G29Win{lab}_{lo:04d}_{hi:04d}'
    im=['G29KrylovTemporalBatch',m,poly]
    s=header(im,ns)+f'''
open RectangularH3.External.G29.Small{b0}{b1}.Bank{bank}
local notation "D" => RectangularH3.Krylov.{m}
'''
    # Namespaces aren't terms: use qualified names throughout.
    s=s.replace(f'local notation "D" => RectangularH3.Krylov.{m}','')
    s+=f'open RectangularH3.Krylov.{poly}\n'
    dq=f'RectangularH3.Krylov.{m}'; a=f'RectangularH3.Krylov.{anchor}'
    s+=f'''
def first (i : Fin remain) : ZMod 1009 := {dq}.getFirst i.val
def last (i : Fin remain) : ZMod 1009 := {dq}.getLast i.val

private theorem sameStatic :
    {dq}.rowTape={a}.rowTape ∧ {dq}.obsTape={a}.obsTape := by decide +kernel

private theorem obsRead : ∀ i : Fin {ell},
    scalar ({lo}+i.val) = (digit (2^32) {dq}.momentsPacked i.val : ZMod 1009) := by decide +kernel
private theorem bitState : ∀ k : Fin {ell+1}, digit (2^32) {dq}.stateMask k.val ≤ 1023 := by decide +kernel
private theorem bitCarry : ∀ k : Fin {ell}, digit (2^32) {dq}.carryMask k.val ≤ 2^22-1 := by decide +kernel
private theorem bitObs : ∀ k : Fin {ell}, digit (2^32) ({dq}.stateMask%{dq}.lim) k.val ≤ 1023 := by decide +kernel

private theorem foldl_sum (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun s j => s+f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]; rfl

private theorem row_read (i : Fin remain) :
    (∑ j : Fin remain, exactScaledNat i j * {dq}.X j.val) =
      {dq}.getState i.val / {dq}.B + 1009*{dq}.getCarry i.val ∧
    {dq}.getState i.val &&& {dq}.stateMask = {dq}.getState i.val ∧
    {dq}.getCarry i.val &&& {dq}.carryMask = {dq}.getCarry i.val ∧
    {dq}.getState i.val % {dq}.B = {dq}.getFirst i.val ∧
    {dq}.getState i.val / {dq}.lim = {dq}.getLast i.val := by
  have h : {dq}.rowOK i.val = true :=
    List.all_eq_true.mp {dq}.checked_rows _ (List.mem_range.mpr i.isLt)
  unfold {dq}.rowOK at h
  have hp := of_decide_eq_true h
  have he : {dq}.getRow i.val = expectedPacked i := by
    change ({dq}.rowTape >>> (352*i.val)) % (2^352) =
      ({a}.rowTape >>> (352*i.val)) % (2^352)
    rw [sameStatic.1]
  rw [he] at hp
  change (rowMass22 {dq}.X 16 (expectedPacked i) = _) ∧ _ at hp
  rw [expected_word_actual_mass] at hp
  exact hp

theorem run : TemporalWindow physical uVec scalar {lo} {hi} first last := by
  intro v hfirst
  have obs := {dq}.checked_observer
  unfold {dq}.obsOK at obs
  have ho := of_decide_eq_true obs
  have heObs : ∀ i, {dq}.getObs i={a}.getObs i := by
    intro i
    change ({dq}.obsTape >>> (10*i)) % 1024 =
      ({a}.obsTape >>> (10*i)) % 1024
    rw [sameStatic.2]
  have hb := temporal_batch_of_tapes (n:=remain) (m:={ell}) (start:={lo})
    (by decide) exactScaledNat exactSupport
    (fun i => {dq}.getState i.val) (fun i => {dq}.getCarry i.val) (fun i => {a}.getObs i.val)
    {dq}.momentsPacked {dq}.observerCarry v last scalar
    exactScaledNat_bound exactScaledNat_zero observer_coefficient_bounds
    (fun _ => Nat.mod_lt _ (by decide))
    (fun _ => Nat.mod_lt _ (by decide))
    (by decide +kernel) (by decide +kernel)
    (fun k hk i => lane_bound_of_mask (row_read i).2.1 (bitState ⟨k,by omega⟩))
    (fun k hk i => lane_bound_of_mask (row_read i).2.2.1 (bitCarry ⟨k,hk⟩))
    (fun k hk => lane_bound_of_mask ho.2.2 (bitObs ⟨k,hk⟩))
    (fun k hk => lane_bound_of_mask ho.2.1 (bitCarry ⟨k,hk⟩))
    (fun k hk => obsRead ⟨k,hk⟩)
    (fun i => by
      have h0 : (digit (2^32) ({dq}.getState i.val) 0 : ZMod 1009) = first i := by
        unfold first digit
        rw [pow_zero,Nat.div_one]
        exact congrArg (fun x : ℕ => (x : ZMod 1009)) (row_read i).2.2.2.1
      rw [h0,exactScaled_eq]
      exact congrFun hfirst i)
    (fun i => by
      have he := (row_read i).2.2.2.2
      have hh : {dq}.getState i.val / {dq}.lim < 2^32 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0<{dq}.lim)).mpr (Nat.mod_lt _ (by decide))
      unfold last digit
      rw [show ((2:ℕ)^32)^{ell} = {dq}.lim from rfl,Nat.mod_eq_of_lt hh,he])
    (fun i => by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [exactScaledNat_zero i j hj,zero_mul])]
      exact (row_read i).1)
    (by
      change (∑ j : Fin remain, {a}.getObs j.val * {dq}.X j.val) =
        {dq}.momentsPacked+1009*{dq}.observerCarry
      rw [Fin.sum_univ_eq_sum_range (fun k => {a}.getObs k * {dq}.X k), ← foldl_sum]
      simpa only [heObs] using ho.1)
  rw [exactScaled_eq] at hb
  refine ⟨hb.1,?_⟩
  intro t ht hu
  have h := hb.2 (t-{lo}) (by omega)
  simpa only [Nat.add_sub_of_le ht] using h
#print axioms run
end
end {ns}
'''
    return dict(mod=write(src,ns.rsplit('.',1)[1],s),ns=ns,lo=lo,hi=hi,firstns=dq,lastns=dq)

def join(src,d,l,r,poly):
    assert l['hi']==r['lo']
    lab=''.join(map(str,(*d['block'],d['bank'])))
    lo=l['lo'];mid=l['hi'];hi=r['hi']; ns=f'RectangularH3.Krylov.G29WinJoin{lab}_{lo:04d}_{hi:04d}'
    s=header([l['mod'],r['mod']],ns)+f'''
open RectangularH3.Krylov.{poly}
def first := {l['ns']}.first
def last := {r['ns']}.last
private theorem same : {r['ns']}.first = {l['ns']}.last := by
  have h : {r['firstns']}.firstTape = {l['lastns']}.lastTape := by decide +kernel
  funext i
  change ({r['firstns']}.readTape {r['firstns']}.firstTape 10 i.val : ZMod 1009) =
    ({l['lastns']}.readTape {l['lastns']}.lastTape 10 i.val : ZMod 1009)
  change ((({r['firstns']}.firstTape >>> (10*i.val)) % 1024 : ℕ) : ZMod 1009) =
    ((({l['lastns']}.lastTape >>> (10*i.val)) % 1024 : ℕ) : ZMod 1009)
  rw [h]

theorem run : TemporalWindow physical uVec scalar {lo} {hi} first last :=
  temporalWindow_join physical uVec scalar {l['ns']}.run {r['ns']}.run same
#print axioms run
end
end {ns}
'''
    return dict(mod=write(src,ns.rsplit('.',1)[1],s),ns=ns,lo=lo,hi=hi,firstns=l['firstns'],lastns=r['lastns'])
def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('workspace',type=Path)
    a=ap.parse_args()
    src=a.workspace/'src';manifest=[json.loads(x) for x in (a.workspace/'BATCH-MANIFEST.jsonl').read_text().splitlines()]
    queue=[];roots=[]
    for f in sorted(a.input.glob('split_*_*_?.json')):
        d=json.loads(f.read_text());lab=''.join(map(str,(*d['block'],d['bank'])))
        events=[r for r in manifest if r['residue']==lab];assert events
        anchor='G29TemporalCompact01L' if lab=='010' else f'G29TemporalBatch{lab}A0'
        pol=poly_data(d,lab,src,anchor);queue.append(pol)
        nodes=[leaf(src,d,r,pol,anchor) for r in events];queue.extend(x['mod'] for x in nodes)
        while len(nodes)>1:
            new=[]
            for i in range(0,len(nodes),2):
                if i+1==len(nodes):new.append(nodes[i])
                else:
                    z=join(src,d,nodes[i],nodes[i+1],pol);new.append(z);queue.append(z['mod'])
            nodes=new
        w=nodes[0];assert w['lo']==0 and w['hi']==2*d['n']
        name=f'G29ExactTemporalDet{lab}';ns=f'RectangularH3.Krylov.{name}'
        s=header([w['mod']],ns)+f'''
open RectangularH3.Krylov.{pol}
private theorem initExact : {w['ns']}.first = vVec := by
  have h : {w['firstns']}.firstTape = vTape10 := by decide +kernel
  funext i
  change ({w['firstns']}.readTape {w['firstns']}.firstTape 10 i.val : ZMod 1009) =
    ((vTape10 >>> (10*i.val))%1024 : ℕ)
  unfold {w['firstns']}.readTape
  rw [h]

theorem exact_det : physical.det≠0 := by
  apply det_of_all_exact_moments
  have h := {w['ns']}.run
  rw [initExact] at h
  exact temporalWindow_moments physical uVec scalar h
#print axioms exact_det
end
end {ns}
'''
        write(src,name,s);queue.append(name);roots.append(name)
        print(lab, len(events), 'leaf modules, final',name,flush=True)
    s=header(['G29Fixed38OfExactTails']+roots,'RectangularH3.External.G29')+'''
theorem grid_fixed_g29 : RectangularH3.GridSpan 25 47 75 608 :=
  grid_fixed_g29_of_exact_tails
    ⟨'''+ ',\n     '.join('RectangularH3.Krylov.'+r+'.exact_det' for r in roots)+'''⟩
#print axioms grid_fixed_g29
end
end RectangularH3.External.G29
'''
    queue.append(write(src,'G29Fixed38TemporalComplete',s))
    (a.workspace/'SEMANTIC-QUEUE.txt').write_text('\n'.join(queue)+'\n')
if __name__=='__main__':main()
