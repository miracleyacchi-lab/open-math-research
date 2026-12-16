from pathlib import Path
import sys
def split(f,p,total,block):
 s='';prev=''
 for start in range(0,total,block):
  w=min(block,total-start)
  cur=f+'_'+str(start+w)
  if not start:s+=f'theorem {cur} : checkRange ({p}) {w}=true := by rfl\n'
  else:
   s+=f'theorem {cur}_step : checkRange (fun j => ({p}) ({start}+j)) {w}=true := by rfl\n'
   s+=f'theorem {cur} : checkRange ({p}) {start+w}=true := cat {prev} {cur}_step\n'
  prev=cur
 s+=f'theorem {f} : checkRange ({p}) {total}=true := {prev}\n'
 return s
if __name__=='__main__':
 a,b,c,r,m=map(int,sys.argv[1:])
 name=f'Crossed{a}_{b}_{c}';ns='RectangularH3.Binary.Cluster.'+name
 p=Path(name+'Data.lean')
 s=p.read_text().split('theorem link')[0]
 s+=split('link',f'anchor data {a} {b} {c} {r}',m,10)
 s+='#print axioms link\nend '+ns+'\n'
 p.write_text(s)
