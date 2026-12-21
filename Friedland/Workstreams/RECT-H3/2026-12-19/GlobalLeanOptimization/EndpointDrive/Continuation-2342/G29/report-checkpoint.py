from pathlib import Path
import hashlib, re
o=Path(__file__).parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
log='\n'.join(t.read_text() for t in o.glob('*.log'))
stat={'strict':0.,'kernel':0.,'wait':0.,'hold':0.}; rss={'strict':0,'kernel':0}
print('module\tsource_SHA256\tolean_SHA256\tstrict_s\tkernel_s\tstrict_RSS_KiB\tkernel_RSS_KiB\tguard_wait_ms\tguard_hold_ms')
for stamp in sorted((o/'log').glob('*.accepted')):
 m=stamp.stem; src=o/'Source'/(m+'.lean'); obj=o/'obj'/(m+'.olean')
 if not src.is_file(): src=o.parent.parent/'h3-publish-2320/G29/Source'/src.name
 a=h(src)
 assert stamp.read_text()==f'{a} strict22-independent\n'
 manifests=[f for f in (o/'log').glob(m+'*.SHA256') if f.read_text().startswith(a+'  ')]
 assert len(manifests)==1,(m,manifests)
 files={Path(f):k for k,f in (s.split() for s in manifests[0].read_text().splitlines())}
 assert all(h(f)==k for f,k in files.items())
 assert src.resolve() in files and obj.resolve() in files
 timing=[]
 for x,cap in [('strict',22),('kernel',17)]:
  f=next(f for f in files if f.suffix=='.'+x)
  z=re.fullmatch(r'wall=([\d.]+) peakKiB=(\d+) exit=0\n',f.read_text())
  assert z and float(z[1])<=cap
  timing.append((z[1],z[2]))
  stat[x]+=float(z[1]);rss[x]=max(rss[x],int(z[2]))
 g=re.search(rf'^module={m} guard_wait_ms=(\d+)\n{m} strict22-independent {a} guard_held_ms=(\d+)$',log,re.M)
 assert g, m
 stat['wait']+=int(g[1])/1000;stat['hold']+=int(g[2])/1000
 print(m,a,h(obj),timing[0][0],timing[1][0],timing[0][1],timing[1][1],g[1],g[2],sep='\t')
(o/'METRICS.txt').write_text(' '.join(f'{k}={v:.3f}s' for k,v in stat.items())+' '+str(rss)+'\n')
