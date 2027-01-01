from pathlib import Path
import sys,re,json,hashlib
p=Path(__file__).resolve().parent
fan=(p/'Fan.lean').read_text().split('\n',1)[1]
for k in sys.argv[1:]:
 f=Path(json.loads((p/'files.json').read_text())[k]['path'])
 s=f.read_text()
 i=s.index('def weightedRows (')
 j=s.index('end ResearchVerification',i)
 t=s[i:j].replace('targetBits ','adjusted ').replace('(h:q*a<2^20) (hm:', '(hLimit:u≤1250) (h:q*a<2^20) (hm:').replace('(target_small u _) (target_small u _)','(adjusted_small u _) (adjusted_small u _)').replace('rw [target_value,target_value,multiplier_correct h] at e\n  exact e','rw [lane_value _ _ hLimit,lane_value _ _ hLimit,multiplier_correct h] at e\n  simp only [restricted,rectangle,mat,_root_.Friedland.Word.Numeric.entry,ZMod.natCast_mod]\n  exact e')
 assert 'lane_value' in t and 'hLimit:u' in t
 s=s[:i]+fan+'\n'+t+s[j:]
 i=s.index('def weightRangeRow ')
 j=len(s)
 s=s.replace('theorem assemble_seed\n','theorem assemble_seed (hLimit : u ≤ 1250)\n').replace('weighted_rows _ _ R _ bot L hw','weighted_rows _ _ R _ bot L hLimit hw').replace('theorem record_closes (seed','theorem record_closes (hLimit : u ≤ 1250) (seed').replace('exact assemble_seed seed','exact assemble_seed hLimit seed').replace('record_closes (a:=','record_closes (hLimit:=by decide) (a:=')
 i=s.index('def weightRangeRow ')
 j=len(s)
 s=s[:i]+s[i:j].replace('targetBits ','adjusted ').replace('(by decide) layout products','(by decide) (by decide) layout products')+s[j:]
 if len(s.encode())>1894400:
  s=re.sub(r'(?m)^set_option maxRecDepth 50000 in\n(?=set_option maxHeartbeats 4000000 in\n(?:def|theorem) )','',s,count=240)
 f.write_text(s)
 print(k,len(s.encode()),hashlib.sha256(s.encode()).hexdigest())
