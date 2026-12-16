"""Restore a pinned flat source tree; never extract arbitrary paths or run archive contents."""
import hashlib, re, tarfile, io, sys
from pathlib import Path
if len(sys.argv)!=3:
    raise SystemExit('usage: python3 restore.py BASE_REPOSITORY_FOLDERS NEW_FLAT_DIRECTORY')
base=Path(sys.argv[1]).resolve()
dest=Path(sys.argv[2])
here=Path(__file__).resolve().parent
def check(val,label):
    if not val: raise SystemExit('mismatch: '+label)
def sha(b):return hashlib.sha256(b).hexdigest()
def gid(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def read(root,path):
    f=(root/path).resolve()
    check(f.is_relative_to(root),path)
    return f.read_bytes()
def lines(rel):return read(here,rel).decode().splitlines()
rows=[l.split('\t')for l in lines('SOURCE_INDEX.tsv')[1:]]
pins={l[66:]:l[:64]for l in lines('Pin/SOURCE_SHA256')}
check([row[0]for row in rows]==list(pins)==[m+'.lean'for m in lines('Pin/ORDER')],'order')
check(len(rows)==273,'source count')
for n,h,g,size,kind,path in rows:
    check(re.fullmatch(r'[A-Za-z0-9_]+\.lean',n) and pins[n]==h and kind in ['base','new','pack'],n)
dest.mkdir(exist_ok=False)
seen=set()
def save(row,b):
    n,h,g,size,kind,path=row
    check(n not in seen and len(b)==int(size) and sha(b)==h and gid(b)==g,n)
    with (dest/n).open('xb')as f:f.write(b)
    seen.add(n)
wanted={}
for row in rows:
    n,h,g,size,kind,path=row
    if kind=='base':save(row,read(base,path))
    elif kind=='new' and (here/path).is_file():save(row,read(here,path))
    else:wanted[path]=row
print('direct source SHA256 and Git IDs:',len(seen))
def unpack(prefix,payload):
    before=len(seen)
    with tarfile.open(fileobj=io.BytesIO(payload),mode='r|xz')as tf:
        for t in tf:
            key=prefix+t.name
            if key not in wanted:continue
            row=wanted[key]
            check(t.isfile() and t.size==int(row[3]),key)
            save(row,tf.extractfile(t).read())
    print(prefix or 'local archive',len(seen)-before,'source hashes verified')
packs={}
for line in lines('PACKED_INPUTS.tsv'):
    tag,p,g,h=line.split('\t')
    z=read(base,p)
    check(gid(z)==g and sha(z)==h,p)
    packs.setdefault(tag,[]).append(z)
for tag,parts in packs.items():unpack(tag+'/',b''.join(parts))
del packs
parts=[]
for line in lines('PARTS_SHA256'):
    z=read(here,line[66:])
    check(sha(z)==line[:64],line[66:])
    parts.append(z)
payload=b''.join(parts)
check(sha(payload)==lines('ARCHIVE_SHA256')[0][:64],'archive')
unpack('',payload)
check(set(pins)==seen,'missing source')
check(all(sha((dest/n).read_bytes())==h for n,h in pins.items()),'readback')
print('PASS 273/273 original Lean source hashes in topological manifest; no kernel replay implied')
