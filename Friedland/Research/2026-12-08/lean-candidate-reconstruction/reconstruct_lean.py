#!/usr/bin/env python3
"""Reproduce archived b85 aggregation and generate a NEW standalone s28 proof packet.

No network, Git writes, or Lean execution. Generated source is not accepted proof.
Use the pinned archive template/old wrapper from the lightweight research checkout.
Output outside the Git repository. Never treat a different SHA256 as the old proof.
"""
import argparse
import hashlib
import json
from pathlib import Path

BASE = 'Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H1.R1'
TEMPLATE = 'Friedland/Research/legacy/priority_seven/seven-even-square-radix/diagnostics/SevenSquareRadix.lean.in'
OLD85 = 'Friedland/Submissions/2026-12-08/formal-submit/files/proofs/' + BASE + '.H4.lean'
TEMPLATE_BLOB = '269f2b80d116b860eec7c2568501a810ddab99e5'
OLD85_SHA = '0b8a8a9671375ea8cd13920edeb4941f3e390f23604df7737ab955e75cf7b03c'
MID85_SHA = 'd8b05ad926b18d74e497def5e13a4b578a90073d299995cf6fb6c25581e23d3a'
FINAL85_SHA = 'd46e963c9f2a90c774671aa8bd505786e0bc8f9f8d8ba07a7eea9d428968d4f0'
NEW85_SHA = '5b76a3908d5aac92894d7dc3e1ea6ac373a964066a1e3f4baffc99d4d5e0b335'
MATRIX28_SHA = '3c3c6d1652601a0a5789e7c5648bdee5d262495b31b52b1a79c047a9fcbc6261'
INV28_SHA = '549fef0b813133979b54fcd0c44a940bbd61928bce8e2fd318c7c4518b3c67ff'
OPTIONS = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
N, R, M, P, WORD_BYTES = 5488, 90, 28, 5670, 709
MODULE = 'FriedlandS28Recovery'


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()


def put(path, text):
    data = text.encode('utf-8') if isinstance(text, str) else text
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.read_bytes() == data, f'not overwriting different bytes: {path}')
    else:
        path.write_bytes(data)
    return {'file': str(path), 'bytes': len(data), 'sha256': sha(data), 'git_blob': blob(data)}


def b85(repo, out):
    raw = (repo / OLD85).read_bytes()
    require(sha(raw) == OLD85_SHA, 'wrong frozen b85 wrapper')
    source = raw.decode('utf-8')
    lines = source.split('\n')
    def decl(start, end, old='', new='', tactic='fin_cases g <;> decide +kernel'):
        txt = '\n'.join(lines[start-1:end])
        if old:
            require(txt.count(old) == 1, 'declaration anchor mismatch')
            txt = txt.replace(old, new)
        return OPTIONS + txt + '\n  ' + tactic + '\n'
    a = (decl(3308,3310)+'\n'+decl(3347,3348)+'\n'+
         decl(3881,3883,'(i j : Fin 62) :','(i : Fin 62) : ∀ j : Fin 62,',
              'fin_cases i <;> decide +kernel')+'\n')
    b = (decl(4884,4885,'(g : Group) (r : LocalRow) (l : Fin 2) (j : LocalOld) :',
              '(g : Group) : ∀ (r : LocalRow) (l : Fin 2) (j : LocalOld),')+'\n'+
         decl(4924,4925,'(g : Group) (r : LocalRow) (l : Fin 2) (j : New) :',
              '(g : Group) : ∀ (r : LocalRow) (l : Fin 2) (j : New),')+'\n'+
         decl(4964,4965,'(g : Group) (r : LocalRow) (l : Fin 2) :',
              '(g : Group) : ∀ (r : LocalRow) (l : Fin 2),')+'\n')
    mid = '\n'.join(lines[:2831])+'\n'+a+'\n'.join(lines[3947:4167])+'\n'+b+'\n'.join(lines[5001:])
    body = mid[mid.index('\n')+1:mid.rindex('\ntheorem OMA.solution')]
    require(len(body.encode()) == 112625 and sha(body.encode()) == MID85_SHA,
            'b85 historical aggregation hash differs')
    old = ('    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cases_zero,\n'
           '      Fin.cases_succ, mul_zero, zero_add, A, matrixOf, rawAug, Fin.val_succ]')
    new = ('    simp only [Matrix.mulVec, dotProduct]\n'
           '    rw [Fin.sum_univ_succ]\n'
           '    simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, A, matrixOf, rawAug, Fin.val_succ]')
    comment = '/-- All 2380 original arm coordinates'
    require(mid.count(old) == mid.count(comment) == 1, 'repair anchor mismatch')
    candidate = mid.replace(old,new).replace(comment, '/- All 2380 original arm coordinates')
    require(sha(candidate.encode()) == NEW85_SHA, 'new b85 candidate differs from reconstruction audit')
    rec = {'scope':'exact intermediate; NEW uncompiled final candidate',
           'historical_body_sha256':sha(body.encode()),
           'historical_final_sha256':FINAL85_SHA,
           'final_matches_historical':sha(candidate.encode())==FINAL85_SHA,
           'files':[put(out/'b85_aggregated_historical_intermediate.lean',mid),
                    put(out/'b85_repaired_UNCOMPILED.lean',candidate)]}
    for item in rec['files']:
        item['file'] = Path(item['file']).relative_to(out).as_posix()
    put(out/'b85_report.json', json.dumps(rec,indent=2)+'\n')
    return rec


def square_rows(factors):
    for i in range(7):
        for j in range(M):
            for k in range(M):
                row = 0
                for t,(x,y,z) in enumerate(factors):
                    xi,yj,zk=(x>>i)&1,(y>>j)&1,(z>>k)&1
                    off=63*t
                    if yj and zk: row |= 1 << (off+i)
                    if xi and zk: row |= 1 << (off+7+j)
                    if xi and yj: row |= 1 << (off+35+k)
                yield row


def octword(v):
    s = format(v,'b')
    w = int(s,8)
    require(format(w,'o') == s, 'radix encoding failed')
    return hex(w)


def arr(name, values, private=True):
    return OPTIONS + ('private ' if private else '') + f'def {name} : Array ℕ := #[\n' + ',\n'.join('  '+octword(v) for v in values) + '\n]\n'


def split_tree(ranges, leaf, indent='  ', var='i'):
    """Generate a proof splitting finite intervals, with no missing/overlapping range."""
    if len(ranges)==1:
        return leaf(ranges[0],indent)
    mid=len(ranges)//2
    cut=ranges[mid][0]
    return (f'{indent}by_cases h{cut} : {var}.val < {cut}\n{indent}·\n'+
            split_tree(ranges[:mid],leaf,indent+'  ',var)+f'{indent}·\n'+
            split_tree(ranges[mid:],leaf,indent+'  ',var))


def s28(repo, cert, out, leaves_only=False):
    f=json.loads((cert/'s28_factors.json').read_text())
    require(len(f)==R and all(len(a)==3 and 0<a[0]<128 and 0<a[1]<2**M and 0<a[2]<2**M for a in f),'bad factors')
    raw=(cert/'s28_inverse.bin').read_bytes()
    require(len(raw)==N*WORD_BYTES and sha(raw)==INV28_SHA,'wrong historical inverse bytes')
    inv=[int.from_bytes(raw[i:i+WORD_BYTES],'little') for i in range(0,len(raw),WORD_BYTES)]
    require(all(v.bit_length()<=P for v in inv),'padding not zero')
    rows=list(square_rows(f))
    require(len(rows)==N and sha(b''.join(v.to_bytes(WORD_BYTES,'little') for v in rows))==MATRIX28_SHA,'wrong historical matrix')
    cols=[0]*P
    for i,row in enumerate(rows):
        while row:
            bit=row&-row;cols[bit.bit_length()-1]|=1<<i;row^=bit
    for i,mask in enumerate(inv):
        image=0
        while mask:
            bit=mask&-mask;image^=cols[bit.bit_length()-1];mask^=bit
        require(image==1<<i,f'bad basis preimage {i}')
    print('ALL_5488_GF2_BASIS_IMAGES_MATCH',flush=True)
    root=out/MODULE
    manifest=[]
    if not leaves_only:
        tmp=(repo/TEMPLATE).read_bytes()
        require(blob(tmp)==TEMPLATE_BLOB,'wrong archived radix template')
        text=tmp.decode('utf-8')
        subs={'M':28,'M2':784,'R':90,'N':5488,'D':10977,'OFFSET':35,'STRIDE':63,'BOUND':92610,'BITS':88}
        for k,v in subs.items():
            text=text.replace('__'+k+'__',str(v))
        require(not any('__'+k+'__' in text for k in subs),'unresolved template placeholder')
        manifest.append(put(root/'Core.lean',text))
    preamble=f'import {MODULE}.Core\n\nnamespace {MODULE}\nopen OMA.TangentRadixSquare\n\n'
    factors=preamble+''.join(arr(name+'words',vals,False)+f'def {name} : Words := fun i => {name}words[i]!\n\n' for name,vals in zip('XYZ',zip(*f)))+f'end {MODULE}\n'
    manifest.append(put(root/'Factors.lean',factors))
    ranges=[(N*k//64,N*(k+1)//64,k) for k in range(64)]
    for start,end,k in ranges:
        count=end-start
        name=f'leaf{k:02d}'
        text=f'import {MODULE}.Factors\n\nnamespace {MODULE}\nopen OMA.TangentRadixSquare\n\n'
        text+=arr('inverse',inv[start:end])+'\n'
        text+=f'private def check (i : ℕ) : Prop :=\n  verified (fastProduct X Y Z inverse[i]! 90) ({start}+i)\n\n'
        chunks=[(a,min(count,a+4),a) for a in range(0,count,4)]
        for a,b,_ in chunks:
            text+=OPTIONS+f'private theorem group{a} : ∀ i : Fin {b-a}, check ({a}+i.val) := by\n  unfold check verified\n  decide +kernel\n\n'
        def leaf(q,ind):
            a,b,_=q
            return (f'{ind}have hi : i.val - {a} < {b-a} := by omega\n'
                    f'{ind}have he : {a} + (i.val - {a}) = i.val := by omega\n'
                    f'{ind}have hc := group{a} ⟨i.val - {a}, hi⟩\n'
                    f'{ind}change check ({a} + (i.val - {a})) at hc\n'
                    f'{ind}rw [he] at hc\n{ind}exact hc\n')
        text+=OPTIONS+f'private theorem allChecks (i : Fin {count}) : check i.val := by\n'+split_tree(chunks,leaf)+'\n'
        text+=f'theorem {name} (i : Fin {count}) :\n  ∃ w : ℕ, verified (fastProduct X Y Z w 90) ({start}+i.val) := by\n  exact ⟨inverse[i.val]!, allChecks i⟩\n\nend {MODULE}\n'
        rec=put(root/f'Leaf{k:02d}.lean',text)
        require(rec['bytes']<512*1024,'leaf exceeds size budget')
        rec.update(start=start,end=end,rows=count)
        manifest.append(rec)
    text=''.join(f'import {MODULE}.Leaf{k:02d}\n' for k in range(64))+f'\nnamespace {MODULE}\nopen OMA.TangentRadixSquare\n\n'
    def join_leaf(q,ind):
        a,b,k=q
        return (f'{ind}have hi : r.val - {a} < {b-a} := by omega\n'
                f'{ind}have he : {a} + (r.val - {a}) = r.val := by omega\n'
                f'{ind}obtain ⟨w, hw⟩ := leaf{k:02d} ⟨r.val - {a}, hi⟩\n'
                f'{ind}change verified (fastProduct X Y Z w 90) ({a} + (r.val - {a})) at hw\n'
                f'{ind}rw [he] at hw\n{ind}exact ⟨w, hw⟩\n')
    text+=OPTIONS+'theorem allRows (r : Fin 5488) :\n  ∃ w : ℕ, verified (fastProduct X Y Z w 90) r.val := by\n'+split_tree(ranges,join_leaf,var='r')+'\n'
    text+='''theorem bounded28 :
    ∃ x : Fin 90 → Fin 7 → Fin 10977, ∃ y z : Fin 90 → Fin 28 → Fin 10977,
      ∀ T : Fin 7 → Fin 28 → Fin 28 → ℂ, ∃ u : Fin 90 → Fin 7 → ℂ,
        ∃ v w : Fin 90 → Fin 28 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ))+
              ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ))+
              ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  exact exactWitness X Y Z (fun r => Classical.choose (allRows r))
    (fun r => Classical.choose_spec (allRows r))

-- Literal complex spanning conclusion of the archived seven-family H3.
theorem spans28 :
  ∃ x : Fin 90 → Fin 7 → ℂ, ∃ y : Fin 90 → Fin 28 → ℂ, ∃ z : Fin 90 → Fin 28 → ℂ,
      ∀ T : Fin 7 → Fin 28 → Fin 28 → ℂ, ∃ u : Fin 90 → Fin 7 → ℂ, ∃ v : Fin 90 → Fin 28 → ℂ,
        ∃ w : Fin 90 → Fin 28 → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  obtain ⟨x,y,z,h⟩ := bounded28
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), h⟩

end FriedlandS28Recovery
'''
    manifest.append(put(root/'Join.lean',text))
    require([i for a,b,_ in ranges for i in range(a,b)]==list(range(N)),'partition failure')
    for item in manifest:
        item['file'] = Path(item['file']).relative_to(out).as_posix()
    record={'scope':'NEW standalone source candidates; no Lean kernel check; not original 85 official files',
            'matrix_sha256':MATRIX28_SHA,'inverse_sha256':INV28_SHA,'basis_images_checked':N,
            'template_git_blob':TEMPLATE_BLOB,'core_included':not leaves_only,
            'files':manifest,'source_bytes':sum(x['bytes'] for x in manifest),'leaves':64}
    put(out/'s28_packet_manifest.json',json.dumps(record,indent=2)+'\n')
    return record


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('case',choices=['b85','s28'])
    p.add_argument('--repo',type=Path,required=True,help='local lightweight research checkout')
    p.add_argument('--certificates',type=Path,help='previous compact backup certificates directory')
    p.add_argument('--out',type=Path,required=True,help='NEW output outside Git')
    p.add_argument('--leaves-only',action='store_true',help='s28 diagnostic: emit leaves and Join but not pinned Core')
    a=p.parse_args()
    require(not a.out.resolve().is_relative_to(a.repo.resolve()), 'generate outside the research checkout')
    if a.case=='b85': result=b85(a.repo,a.out)
    else:
        require(a.certificates is not None,'--certificates is required for s28')
        result=s28(a.repo,a.certificates,a.out,a.leaves_only)
    print(json.dumps({k:v for k,v in result.items() if k!='files'},indent=2),flush=True)
    print('SOURCE_GENERATION_ONLY; LEAN_NOT_RUN; REMOTE_WRITES=0')

if __name__=='__main__':main()
