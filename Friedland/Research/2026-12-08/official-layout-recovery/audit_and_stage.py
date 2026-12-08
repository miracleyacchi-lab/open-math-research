#!/usr/bin/env python3
"""Offline integrity audit and assembly of Friedland candidate batches.
This is not Lean verification or an automatic submitter. No network or Git writes.
"""
import argparse, hashlib, json, re, shutil
from pathlib import Path
BASE='Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H1.R1'
ARCH='Friedland/Submissions/2026-12-08/formal-submit/files'
EXACT={
 'reductions/'+BASE+'.lean':'a61ea60d53788f4adc89c393e5df5b97865c58bf037e7eb1c2340f7e02c8dc71',
 'reductions/'+BASE+'.H1.R1.lean':'c72b53a30221259b86a61d657457755bb20184cc4455f5a1d3c53ab96a1f93a4',
 'proofs/'+BASE+'.H1.R1.H1.lean':'fe705d002e9db72c5026d894a5abac79f2be507501dc0ba3a56687a7b39bb1de',
 'proofs/'+BASE+'.H1.R1.H2.lean':'ebbfb0ce573ff944991e736576fcafd6e095c1abf21e62bb8560e7c8e7d97ffd',
 'proofs/'+BASE+'.H1.R1.H3.lean':'27cb6a5acab2a9f0a0d01b65fcfb35d46c6b11241140cbdc7dcfd307e377c37f',
 'proofs/'+BASE+'.H1.R1.H4.lean':'86e1834a8bd5054b49f34334bb257a217eb1daf66eef8e3c965c7dbe2093976b',
 'reductions/'+BASE.removesuffix('.H1.R1')+'.H2.R1.lean':'2da8fd4e42989d658115c34bc890851e3b61ea918f6614962af65a4ba0d87ede',
}
INV='549fef0b813133979b54fcd0c44a940bbd61928bce8e2fd318c7c4518b3c67ff'
MAT='3c3c6d1652601a0a5789e7c5648bdee5d262495b31b52b1a79c047a9fcbc6261'

def require(p,msg):
    if not p:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def ns(x):return 'OMA.R_'+re.sub('[^A-Za-z0-9]','_',x)
def imp(x):return 'OMAReductions.R_'+re.sub('[^A-Za-z0-9]','_',x)
def safe_path(s):
    p=Path(s);require(len(p.parts)==2 and p.parts[0] in ('proofs','reductions') and re.fullmatch(r'[A-Za-z0-9_.-]+\.lean',p.name),'unsafe source path: '+s);return p

def audit(root,cert):
    m=json.loads((root/'candidate_manifest.json').read_text());items=m['files']
    require(m['inverse_sha256']==INV and m['matrix_sha256']==MAT,'manifest pins differ')
    require(len(items)==85 and len({r['file'] for r in items})==85,'candidate count or duplicate path')
    reds=[r for r in items if r['kind']=='reduction'];proofs=[r for r in items if r['kind']=='proof']
    require(len(reds)==21 and len(proofs)==64,'partition count')
    table={r['file']:r for r in items};rootpath='reductions/'+BASE+'.H3.R1.lean'
    require(rootpath in table and (table[rootpath]['row_start'],table[rootpath]['row_end'])==(0,5488),'root span')
    factors=json.loads((cert/'s28_factors.json').read_text());F=sum((x|(y<<7)|(z<<35))<<(63*t) for t,(x,y,z) in enumerate(factors))
    inverse=(cert/'s28_inverse.bin').read_bytes();require(sha(inverse)==INV and len(inverse)==5488*709,'certificate changed')
    checked_rows=[];counted=0;max_bytes=0
    for r in items:
        p=safe_path(r['file']);raw=(root/p).read_bytes();text=raw.decode()
        require(len(raw)==r['bytes']<=512*1024 and sha(raw)==r['sha256'] and blob(raw)==r['git_blob'],'hash/size mismatch '+r['file'])
        require('"' not in text and not re.search(r'(?m)^\s*#(?:check|eval|print|reduce|synth)\b',text),'forbidden string or diagnostic')
        imports=re.findall(r'(?m)^import (.+)$',text);dep=r['prerequisite'];rid=Path(dep).stem
        require(imports and imports[0]==imp(rid) and all(x=='Mathlib' or x.startswith('Mathlib.') for x in imports[1:]),'incorrect imports '+r['file'])
        require(dep in table or dep=='reductions/'+BASE+'.lean','missing dependency '+dep)
        if r['kind']=='reduction':
            children=[x for x in items if x['prerequisite']==r['file']]
            require(len(children)==4,'reduction does not have four children')
            a,b=r['row_start'],r['row_end'];wanted=[(a+(b-a)*k//4,a+(b-a)*(k+1)//4) for k in range(4)]
            require(sorted((x['row_start'],x['row_end']) for x in children)==wanted,'child coverage')
            require(re.findall(r'(?m)^def H([1-4]) : Prop :=',text)==list('1234'),'H declarations')
            require(all(n<=2000 for n in r['hypothesis_characters']),'large hypothesis')
            require(text.count(hex(F))>=4,'fixed factor word absent')
        else:
            require(text.count('theorem OMA.solution :')==1,'solution declaration count')
            step=p.stem;require(f'theorem OMA.solution : {ns(rid)}.{step.rsplit(".",1)[1]} :=' in text,'incorrect literal target')
            a,b=r['row_start'],r['row_end'];checked_rows.extend(range(a,b))
            section=text.split('private def inverse : Array ℕ := #[\n',1)[1].split('\n]',1)[0]
            words=re.findall(r'0x[0-9a-f]+',section);require(len(words)==b-a,'inverse count')
            for i,w in enumerate(words,a):
                octal=format(int(w,16),'o');require(set(octal)<=set('01'),'bad radix digit')
                v=int(octal,2);require(v==int.from_bytes(inverse[i*709:(i+1)*709],'little'),'literal preimage differs')
            require(hex(F) in text,'fixed factor word absent')
        counted+=len(raw);max_bytes=max(max_bytes,len(raw))
    require(sorted(checked_rows)==list(range(5488)),'leaf rows missing or duplicate')
    require(counted==m['total_bytes'] and max_bytes==m['max_bytes'],'aggregate size mismatch')
    return dict(status='LOCAL_STRUCTURAL_AUDIT_PASSED_NOT_OFFICIAL_LINT_OR_LEAN',reductions=21,proofs=64,rows=5488,bytes=counted,max_bytes=max_bytes,source_count=85)

def stage(args,root,cert):
    require(args.research is not None and args.out is not None,'stage needs --research and --out')
    out=args.out.resolve();repo=args.research.resolve()
    require(not out.is_relative_to(repo) and not any((p/'.git').exists() for p in (out,*out.parents)),'stage outside any Git checkout')
    require(not out.exists() or not any(out.iterdir()),'output must be absent or empty')
    entries={}
    for path,expected in EXACT.items():
        src=repo/ARCH/safe_path(path);require(src.is_file(),'missing archive source '+str(src));raw=src.read_bytes();require(sha(raw)==expected,'archive hash mismatch '+path);entries[path]=raw
    if args.mode=='s28':
        audit(root,cert)
        for r in json.loads((root/'candidate_manifest.json').read_text())['files']:entries[r['file']]=(root/safe_path(r['file'])).read_bytes()
    require(len(entries)==(7 if args.mode=='first' else 92),'stage file count')
    out.mkdir(parents=True,exist_ok=True)
    for p,b in entries.items():
        dest=out/'lean'/safe_path(p);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
        require(dest.read_bytes()==b,'read-back failed '+p)
    status=dict(mode=args.mode,files=[dict(path=p,sha256=sha(b),git_blob=blob(b),bytes=len(b)) for p,b in sorted(entries.items())],
      official_check='NOT_RUN',submission='NOT_SUBMITTED',missing=['b10','b28','b85','boundary split'] if args.mode=='s28' else ['remaining H1 conditions'],scope='staging only; official checks and eligibility must be completed before sending')
    (out/'STAGING.json').write_text(json.dumps(status,indent=2)+'\n')
    print('STAGED',len(entries),'SOURCES; NO PR CREATED; LEAN NOT RUN',flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--root',type=Path,default=Path(__file__).resolve().parent/'s28_candidates');p.add_argument('--certificates',type=Path,default=Path(__file__).resolve().parent/'certificates');p.add_argument('--mode',choices=['audit','first','s28'],default='audit');p.add_argument('--research',type=Path);p.add_argument('--out',type=Path);args=p.parse_args()
    if args.mode=='audit':print(json.dumps(audit(args.root,args.certificates),indent=2))
    else:stage(args,args.root,args.certificates)
if __name__=='__main__':main()
