from pathlib import Path as P
from sys import argv
def gen(path,name):
 s=P(path).read_text()
 keys=[a+32*b+4096*c for a,b,c,_ in (map(int,l.split()[1:]) for l in s.splitlines() if l.startswith("7 "))][::-1]
 statement=', '.join(map(str,keys))
 t='''import SplitBatch27
namespace RectangularH3.SplitBatch27
set_option maxHeartbeats 1024000000
set_option maxRecDepth 32768
''' + f'''
def {name}Keys : List Nat := [{statement}]
theorem {name}Proof : Batch {name}Keys := by
  split_batch_proof "
''' + s + '"\n' + f'#print axioms {name}Proof\nend RectangularH3.SplitBatch27\n'
 P(name+'.lean').write_text(t)
 print(name,len(keys),len(s.splitlines()))
if __name__=='__main__':
 for p in argv[1:]:gen(p,'Narrow27'+P(p).stem)
