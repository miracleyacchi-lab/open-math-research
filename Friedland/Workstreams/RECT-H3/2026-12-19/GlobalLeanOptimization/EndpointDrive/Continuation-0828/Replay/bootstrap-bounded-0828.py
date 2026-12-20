import re,pathlib,subprocess,sys,os
base=pathlib.Path.cwd()
math=base/'h3-restored-v4/.lake/packages/mathlib'
obj=base/'h3-complex-instance-native/obj'
lock=base/'h3-recovery-tools/lean.lock'
seen=set(); order=[]
def run(m):
 if m in seen:return
 seen.add(m); p=pathlib.Path(m.replace('.','/')+'.lean')
 if not (math/p).is_file():return
 cached=any((d/p.with_suffix('.olean')).is_file() for d in (obj,math/'.lake/build/lib/lean'))
 for l in (math/p).read_text().splitlines():
  x=re.match(r'(?:(?:public|meta) )*import (Mathlib\.[\w.]+)',l)
  if x:run(x[1])
 if not cached:order.append(p)
run('Mathlib.Analysis.Complex.Polynomial.Basic');print('Remaining:',len(order),flush=True)
env=os.environ.copy();env['PATH']=str(base/'h3-recovery-tools/lean-4.33.1-linux/bin')+':'+env['PATH']; env['LEAN_PATH']=':'.join(map(str,[obj,*sorted((base/'h3-restored-v4/.lake/packages').glob('*/.lake/build/lib/lean'))]))
for i,p in enumerate(order,1):
 if i > 12:break
 out=obj/p.with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 print(i,len(order),p,flush=True)
 if subprocess.call(['flock','-w','120',str(lock),'bash','-c','awk \'/^MemAvailable:/ {exit $2<4450000?1:0}\' /proc/meminfo || exit 75; exec "$@"','guard','timeout','-k','5','45','lean','-j1','-M3350','-DwarningAsError=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3','--root='+str(math),'-o',str(out),str(math/p)],cwd=base/'h3-restored-v4',env=env):sys.exit(1)
