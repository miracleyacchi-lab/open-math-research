"""Read-only source audit: python3 restore_unit41.py TREE SUPPLEMENT_ZIP ORIGINAL_UNIT [FRESH_DIR].
TREE may be a git clone containing PIN, or a plain exported directory of that revision.
The optional fourth argument must not exist. No Lean or network commands are run.
"""
from pathlib import Path
import csv,hashlib,json,os,re,subprocess,sys,zipfile
D=Path(__file__).resolve().parent

def require(value,label):
    if not value: raise ValueError(label)
def digest(data):
    return hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def deps(data):
    return re.findall(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(\S+)',data.decode())

def restore(tree,supp,old,out=None):
    pin=(D/'PIN').read_text().strip()
    require(re.fullmatch('[0-9a-f]{40}',pin),'revision')
    require(digest(supp.read_bytes())=='67e96e7bc8ecefd1a97150a2ac0a32f31ae8817e0a18ee1e975f1141bf73cfdb','supplement hash')
    require(digest((old/'SHA256SUMS').read_bytes())=='9162cdf4ed733a84761c4ba04b5eb37880329781a51eb3911b48e2e1a72029ee','Unit25 version')
    paths=list(csv.DictReader((D/'PATHS.tsv').read_text().splitlines(),delimiter='\t'))
    graph=json.loads((D/'LOCAL_DAG.json').read_text())
    records=graph['modules']
    order=[e['module'] for e in paths]
    require(order==list(records)==(D/'ORDER').read_text().splitlines(),'order')
    require(len(records)==263,'local module count')
    require((D/'LOCAL_CLOSURE.sha256').read_text()==''.join(r['source_sha256']+'  '+m+'.lean\n' for m,r in records.items()),'source hashes')
    old_dag=json.loads((old/'LOCAL_DAG.json').read_text())
    require(list(old_dag['modules'])==order and old_dag['external_imports']==graph['external_imports'],'old and corrected order')
    require([m for m in order if old_dag['modules'][m]!=records[m]]==['PacketBinMoments','PacketBinExtract'],'unexpected differences')
    for m in order:require(old_dag['modules'][m]['imports']==records[m]['imports'],m+': direct imports changed')
    use_git=(tree/'.git').exists()
    env=dict(os.environ,GIT_NO_LAZY_FETCH='1',GIT_TERMINAL_PROMPT='0',GIT_ALLOW_PROTOCOL='')
    def from_tree(path):
        if use_git:
            return subprocess.check_output(['git','--no-replace-objects','-C',str(tree),'cat-file','blob',pin+':'+path.as_posix()],env=env)
        return (tree/path).read_bytes()
    counts={'repository':0,'supplement':0,'bridge':0,'original':0}
    files={}
    external=set()
    with zipfile.ZipFile(supp) as z:
        for entry in paths:
            m=entry['module'];record=records[m];p=Path(entry['path']);w=entry['where']
            require(re.fullmatch('[A-Za-z0-9_]+',m) and p.name==m+'.lean' and not p.is_absolute() and '..' not in p.parts,m+': path')
            if w=='repository':
                require(p.parts[0]=='Friedland',m+': repository')
                data=from_tree(p)
            else:
                require(len(p.parts)==1,m+': local path')
                if w=='supplement':data=z.read(p.name)
                elif w=='bridge':data=(D/p).read_bytes()
                elif w=='original':data=(old/p).read_bytes()
                else:raise ValueError(w)
            require(digest(data)==record['source_sha256'] and blob(data)==entry['git_blob'],m+': hash')
            require(deps(data)==record['imports'],m+': direct imports')
            for a in record['imports']:
                if a in files:continue
                require(a.split('.')[0] in {'Mathlib','Lean','Init','Batteries','Std','Aesop'},m+': missing '+a)
                external.add(a)
            files[m]=data;counts[w]+=1
    require(sorted(external)==graph['external_imports'],'external imports')
    require(counts=={'repository':194,'supplement':64,'bridge':2,'original':3},'origin counts')
    if out is not None:
        out.mkdir(exist_ok=False)
        for m,data in files.items():
            with (out/(m+'.lean')).open('xb') as f:f.write(data)
    print('Pinned repository:',pin,'git blobs' if use_git else 'exported tree')
    print('Verified:',counts,'local:',len(files),'external imports:',len(external))
    print('Relative to frozenEchoUnit41: two source fingerprints corrected; imports, order and terminal unchanged.')
    print('Source restoration only; no new compile, kernel replay or official check.')
if __name__=='__main__':
    if len(sys.argv) not in (4,5):raise SystemExit(__doc__)
    restore(*map(Path,sys.argv[1:]))
