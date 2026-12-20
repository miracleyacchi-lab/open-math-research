from pathlib import Path
import subprocess,hashlib,json
base=Path(__file__).resolve().parent
root=base.parent
pin='c6cab75e84e4975c24e842bc53fe0d92b6df7419'
paths={Path(p).name:p for p in (root/'h3-lowdeficit-bundle/paths').read_text().splitlines()}
paths.update({n:'Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width/'+n for n in ('poles.py','POLES.md')})
def git(s): return subprocess.check_output(['git','-C',str(root/'h3-restored-v4'),s[0],*s[1:]])
def sha(b): return hashlib.sha256(b).hexdigest()
def entry(name, path, raw, src):
    raw.decode('utf-8','strict')
    gitblob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    return ('\n========== BEGIN '+name+' ==========\nsource: '+src+'\npath: '+path+'\nbytes: '+str(len(raw))+'\nsha256: '+sha(raw)+'\ngit_blob_sha1: '+gitblob+'\n--- raw content ---\n').encode()+raw+('\n========== END '+name+' ==========\n').encode()
def original(n):
    p=paths[n]; ref=git(['rev-parse',pin+':'+p]).decode().strip()
    if n=="POLES.md": d=(base/"POLES.md.fetched").read_bytes()
    elif n=="poles.py": d=(root/"h3-fivecore-poles/original/poles.py.pin").read_bytes()
    else: d=(root/"h3-lowdeficit-bundle/fetch"/n).read_bytes()
    lf=d.replace(b'\r\n',b'\n')
    candidates=[]
    for x in [d,lf,lf.replace(b'\n',b'\r\n')]:
        candidates.extend([x,x[:-1],x+b'\n',x+b'\r\n'])
    raw=next(a for a in candidates if hashlib.sha1(b'blob '+str(len(a)).encode()+b'\0'+a).hexdigest()==ref)
    return entry(n,p,raw,pin)
def write(n,b):
    (base/n).write_bytes(b)
    print(n,len(b),sha(b))
ns=('CHARGED_SCHUBERT.md','FOLDED_CROSSES.md','CONTACT_FLAG.md','EXACT_CONTACT_FLAG.md','HIGHER_RANK.md')
head=('SHARED_SPINE | Gemini 参照用・固定原資料5点 | UTF-8 非圧縮\n'
'【案内（原文外）】 同じ固定 P・同じ配置での Schubert 回避、真正接触次元、式(4)を照合するための原文。Case 3a が既に Lean 合格したことを意味しない。\n'
'参照順：CHARGED_SCHUBERT（交差費用）、FOLDED_CROSSES（折畳みと半幅）、CONTACT_FLAG と EXACT_CONTACT_FLAG（同一旗・接触次元）、HIGHER_RANK（階数・一般位置）。\n'
'各 --- raw content --- の直後から bytes に示す原文を無修正で収録。固定コミット '+pin+'。\n').encode()
write('SHARED-SPINE-fixed-sources-20261220.txt',head+b''.join(original(n) for n in ns))
datap='h3-fivecore-poles/generated/poles.json'
data=(root/datap).read_bytes()
d=json.loads(data)
assert len(d['reserve']['augmented'])==6 and d['exception']['cotangentCert']['rank']==25
author=(root/'h3-fivecore-poles/incoming/FIVECORE-POLES-regenerate(1).py').read_bytes()
head=('POLES | 固定原証明・再生成器・全数値入力 | UTF-8 非圧縮\n'
'【案内（原文外）】 poles.py は固定原本。FIVECORE-POLES-regenerate.py は共有済みの再生成器で全入力を内蔵する。Python 3 + SymPy で python FIVECORE-POLES-regenerate.py --out generated を実行。\n'
'同梱 poles.json は例外27×25、radial、Aug0–5、2つのbatchを含む数値証明書。JSON数値証明書の存在は独立Lean検証の完了を意味しない。\n'
'余剰列の訂正（1始まり）：(α+10(u−1), β+20(u−1), C_u−C_1)。α=1、β=2。原資料は無改変。\n').encode()
write('POLES-exact-certificates-full-20261220.txt',head+original('POLES.md')+original('poles.py')+entry('FIVECORE-POLES-regenerate.py','FIVECORE-POLES-regenerate.py',author,'user-supplied regeneration script')+entry('poles.json','generated/poles.json',data,'exact generated numerical witnesses, all six augmentations'))
