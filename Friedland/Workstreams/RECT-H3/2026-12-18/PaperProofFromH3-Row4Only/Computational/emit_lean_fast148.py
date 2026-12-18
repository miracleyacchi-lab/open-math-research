from pathlib import Path
import json,sys
nrows=int(sys.argv[1])
allrows=json.loads(Path('PureFastCertified148.json').read_text())
rows=[(a-1,b,c,k,z) for a,b,c,k,z in allrows[:nrows]]
assert len(rows)==nrows==len(set((a,b,c) for a,b,c,k,z in rows))
code=[];names=[];checks=[]
for i in range(0,len(rows),6):
 n=f'pure148_{i//6}';names.append(n);checks.append(n+'_pass')
 code.append(f'def {n} : List Point148 := [\n '+',\n '.join(map(str,rows[i:i+6]))+'\n]')
 code.append(f'set_option maxRecDepth 8000 in\nset_option maxHeartbeats 1500000 in\ntheorem {n}_pass : {n}.all (fun p => decide (entryOk148 p)) = true := by decide +kernel')
code.append('def checkedPureChunks148 : List (List Point148) := ['+', '.join(names)+']')
code.append('theorem checkedPureChunks148_pass : checkedPureChunks148.all (fun r => r.all (fun q => decide (entryOk148 q))) = true := by\n  simp [checkedPureChunks148,'+', '.join(checks)+']')
Path('SmallWideFastCatalog148.lean').write_text(Path('FastCatalog148.template').read_text().replace('__GENERATED__','\n\n'.join(code)))
print(nrows,len(names))
