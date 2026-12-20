from pathlib import Path
import hashlib, re, sys
w=Path(__file__).resolve().parent
src=w/'src'
sha=lambda b: hashlib.sha256(b).hexdigest()
defs={}
manifest=[]
for m in sys.argv[1:]:
 p=src/f'{m}.lean'; b=p.read_bytes(); s=b.decode()
 name=re.search(r'(?m)^def (allocations\w+) ',s)[1]
 header='import ThirdNumericAllocationPilotNext\n\nnamespace RectangularH3.EarlyTransport46\n'
 inner=s[s.index('set_option'):s.index('theorem '+name+'_checked')]
 v0=inner.index('def '+name+' ')
 op=inner[v0:]
 rows=re.findall(r'^  (\(.*\))[,]?\]?$',op,re.M)
 assert rows and all(re.match(r'\(\d+, \d+, \[',row) for row in rows)
 origdecl=s[s.index('theorem '+name+'_checked'):].split(' := by',1)[0]
 assert re.search(r'allocReceiptNext (\d+) ',origdecl)
 a=re.search(r'allocReceiptNext (\d+) ',origdecl)[1]
 defn=op.replace('def '+name+' ','def '+name+'_archive ',1).strip()
 assert defn.replace('def '+name+'_archive ','def '+name+' ',1)==op.strip()
 data=header+defn+'\nend RectangularH3.EarlyTransport46\n'
 (src/f'{m}ArchiveData.lean').write_text(data)
 bits=[f'import {m}ArchiveData\n\nnamespace RectangularH3.EarlyTransport46\nset_option maxHeartbeats 30000000\nset_option maxRecDepth 24000\n']
 for i,row in enumerate(rows):
  bits.append(f'private def {name}_split_row{i} : ℕ × ℕ × List (ℕ × ℕ × ℕ) := {row}\n')
  bits.append(f'private theorem {name}_split_ok{i} : allocReceiptNext {a} ({name}_split_row{i}).1 ({name}_split_row{i}).2.1 ({name}_split_row{i}).2.2 := by\n  decide +kernel\n')
 named=', '.join(f'{name}_split_row{i}' for i in range(len(rows)))
 args=', '.join(f'{name}_split_ok{i}' for i in range(len(rows)))
 bits.append(f'abbrev {name} := {name}_archive\n')
 bits.append(f'theorem {name}_table_exact : {name} = [{named}] := rfl\n')
 bits.append(origdecl+' := by\n')
 bits.append(f'  rw [{name}_table_exact]\n  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]\n  exact ⟨{args}⟩\n\n')
 bits.append(s[s.index('theorem '+name+'_receipt'):])
 rebuilt='\n'.join(bits)
 (src/f'{m}Restored.lean').write_text(rebuilt)
 defs[m]=m+'Restored'
 manifest.append(f'{m}\t{sha(b)}\t{sha(data.encode())}\t{sha(rebuilt.encode())}\t{len(rows)}\tallocReceiptNext {a}')
orig=src/'ThirdFiniteAllocationGridLatestNext.lean'; b=orig.read_bytes(); z=b.decode()
for m,new in defs.items():
 z,num=re.subn(r'(?m)^import '+m+r'$', 'import '+new,z)
 assert num==1
(src/'ThirdFiniteAllocationGridLatestRestoredNext.lean').write_text(z)
(w/'SPLIT-IDENTITY.tsv').write_text('module\toriginal_sha256\tdata_sha256\tsplit_sha256\trows\tpredicate\n'+'\n'.join(manifest)+'\n')
(w/'order-223-split.txt').write_text(''.join(m+'ArchiveData\n'+m+'Restored\n' for m in defs)+'ThirdFiniteAllocationGridLatestRestoredNext\n')
