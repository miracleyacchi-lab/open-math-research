"""Retrieve only 15 authorized pinned repository inputs needed for the
generated proof. Checks historical SHA-256 and Git blob IDs. No shell code
in archives is executed and no archive paths are extracted."""
import csv,hashlib,io,subprocess,sys,tarfile
from pathlib import Path
commit='d367950139538e540e52769a5f49dd9bf3ef0db7'
wave='Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave41/Early/Sources/'
here=Path(__file__).resolve().parent
repo,dest=sys.argv[1:]
dest=Path(dest)
dest.mkdir(exist_ok=False)
def sha(b):return hashlib.sha256(b).hexdigest()
def gid(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def show(path):return subprocess.check_output(['git','-C',repo,'show',commit+':'+path])
idx=show(wave+'SOURCE_INDEX.tsv')
original={r['file']:r for r in csv.DictReader(idx.decode().splitlines(),delimiter='\t')}
inp=list(csv.DictReader((here/'SOURCE_INPUTS.tsv').read_text().splitlines(),delimiter='\t'))
assert len(inp)==15
want={}
for r in inp:
    assert original[r['file']]==r and r['origin']=='pack'
    assert '/' not in r['file'] and r['file'].endswith('.lean')
    want[r['path']]=r
parts={}
for line in show(wave+'PACKED_INPUTS.tsv').decode().splitlines():
    tag,path,g,h=line.split('\t')
    if not any(s.startswith(tag+'/') for s in want):continue
    z=show(path);assert sha(z)==h and gid(z)==g
    parts.setdefault(tag,[]).append(z)
for tag,bs in parts.items():
    with tarfile.open(fileobj=io.BytesIO(b''.join(bs)),mode='r|xz') as tf:
        for member in tf:
            wanted=tag+'/'+member.name
            if wanted not in want:continue
            r=want.pop(wanted)
            assert member.isfile() and member.size==int(r['bytes'])
            z=tf.extractfile(member).read()
            assert sha(z)==r['sha256'] and gid(z)==r['git_blob']
            (dest/r['file']).write_bytes(z)
assert not want
print('15 required historical source objects verified; no historical module built')
