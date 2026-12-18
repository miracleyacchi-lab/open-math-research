import json,sys
from pathlib import Path
r=json.load(open(sys.argv[1]))["rows"]
assert len(r)==30
def write(n,s,imps='import SplitUnitRules165'):
 Path(n+'.lean').write_text(imps+'\nnamespace RectangularH3.SmallWide.Split165\nopen RectangularH3.SmallWide.Split162.Pilot\n'+s+'\nend RectangularH3.SmallWide.Split165\n')
defs='def receiptThird (s : Fin 30) : List ℕ := match s.val with\n'+''.join('  | %d => [%s]\n'%(i,','.join(map(str,x["third_labels"]))) for i,x in enumerate(r))+'  | _ => []\n'
write('SplitUnitThirdTable165',defs)
for z in range(3):
 body=''
 for i in range(z*10,z*10+10):
  body+=f'''theorem seatRule{i} : (receiptThird {i}).length=27 ∧
    ((unitLabels {i}).zip (receiptThird {i})).all
      (fun v => decide (unitRule v.1 v.2)) = true := by decide +kernel
'''
 write('SplitUnitCheck'+str(z)+'165',body,'import SplitUnitThirdTable165')
