#!/usr/bin/env python3
"""Emit small scalar-only Lean table shards from already-preserved exact
arithmetic plan data. NO search, new rank, or residual membership decision.
Actual physical bridge is separate; all_valid is not accepted until strict/K.
Use --start/--count after parent-authorized arithmetic slot. Defaults to
one first shard only, no repeated resource-heavy run.
"""
import argparse, hashlib, json
from pathlib import Path
P=Path(__file__).resolve().parent
C=P.parent/'h3-dot-fa-window'
ap=argparse.ArgumentParser()
ap.add_argument('--family',choices=['1451','869','76','329','809','41','6'],required=True)
ap.add_argument('--start',type=int,default=0)
ap.add_argument('--count',type=int,default=1)
ap.add_argument('--batch',type=int,default=8)
ap.add_argument('--output',type=Path,default=P/'scalar-shards-v2')
ns=ap.parse_args()
def read(n,base=C):
 p=base/n
 data=p.read_bytes()
 return json.loads(data),{'name':n,'sha256':hashlib.sha256(data).hexdigest(),'size':len(data)}
if ns.family=='1451':
 rows,hr=read('FA-Packet34-format-owners.json')
 donor,hd=read('FA-Packet34-unique-plans.json')
 maxrows,hm=read('FA-CompactReceiverMaxArm-1451.json')
 bykey={tuple(x[k] for k in ('a','b','c','r')):x['maxArm'] for x in maxrows}
 assert len(rows)==1451 and len(bykey)==1451
 for row in rows:
  key=tuple(row[k] for k in ('a','b','c','r'))
  row['maxArm']=bykey[key];row['s']=2
 refs=[hr,hd,hm]
elif ns.family=='869':
 rows,hr=read('FA-OtherShift-compact-owners-869.json')
 donor,hd=read('FA-OtherShift-unique-plans.json')
 assert len(rows)==869
 refs=[hr,hd]
elif ns.family=='6':
 rows,hr=read('FA-ColorSixProbe-rows.json',P)
 donor,hd=read('FA-ColorSixProbe-plans.json',P)
 assert len(rows)==6
 refs=[hr,hd]
elif ns.family=='809':
 rows,hr=read('FA-S2DirectCompact-rows.json',P)
 donor,hd=read('FA-S2DirectCompact-plans.json',P)
 assert len(rows)==809
 refs=[hr,hd]
elif ns.family=='41':
 rows,hr=read('FA-SignedHallTwoColor-owners.json',P)
 donor,hd=read('FA-SignedHallTwoColor-unique-plans.json',P)
 assert len(rows)==41
 refs=[hr,hd]
elif ns.family=='329':
 rows,hr=read('FA-ThreeColorRepartition-owners.json',P)
 donor,hd=read('FA-ThreeColorRepartition-unique-plans.json',P)
 assert len(rows)==329
 refs=[hr,hd]
else:
 rows,hr=read('FA-ThreeShiftTwoColor-owners-76.json')
 donor,hd=read('FA-ThreeShiftTwoColor-unique-plans.json')
 assert len(rows)==76
 refs=[hr,hd]
def arr(values):
 return '#['+','.join(map(str,values))+']'
def encode_donor(z):
 if ns.family=='6':
  d,M,groups=z
  return '⟨'+str(d)+','+str(M)+','+arr('⟨'+','.join(map(str,g[:3]))+','+arr(g[3])+'⟩' for g in groups)+'⟩'
 if ns.family=='809':
  d,M,groups=z
  return '⟨'+str(d)+','+str(M)+','+arr('⟨'+','.join(map(str,g[:4]))+','+arr(g[4])+','+arr(g[5])+'⟩' for g in groups)+'⟩'
 if ns.family in ('76','329','41'):
  d,M,groups=z
  return '⟨'+str(d)+','+str(M)+','+arr('⟨'+','.join(map(str,g))+'⟩' for g in groups)+'⟩'
 d,M,ea,eb,y,A,B,p,q,mask=z
 return '⟨'+','.join([str(d),str(M),arr(A),arr(B),str(p),str(q),str(mask)])+'⟩'
def indices(row):
 return row['plans'] if ns.family in ('76','329','809','41','6') else [v[0] for v in row['plans']]
out=ns.output
out.mkdir(parents=True,exist_ok=True)
for pos in range(ns.start,min(len(rows),ns.start+ns.count),ns.batch):
 chunk=rows[pos:min(len(rows),ns.start+ns.count,pos+ns.batch)]
 ids=list(dict.fromkeys(i for row in chunk for i in indices(row)))
 remap={i:n for n,i in enumerate(ids)}
 num=len(chunk)
 m=f"FAScalarBool{ns.family}Rows{pos:04d}N{num:03d}2039"
 if ns.family=='6':
  imp='FAV24ScalarColorCheckV22039'
  ns0='RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable'
  donorType='Donor'
  rowType='RectangularH3.FA2039S.ScalarPacketTable2039.Row'
  valid='Row.valid donors (rows[i.val]!)'
 elif ns.family=='809':
  imp='FAV24ScalarDirectTableV22039'
  ns0='RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable'
  donorType='Donor'
  rowType='RectangularH3.FA2039S.ScalarPacketTable2039.Row'
  valid='Row.valid donors (rows[i.val]!)'
 elif ns.family in ('76','329','41'):
  imp='FAV24ScalarGroupTableV22039'
  ns0='RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable'
  donorType='Donor'
  rowType='RectangularH3.FA2039S.ScalarPacketTable2039.Row'
  valid='Row.valid donors (rows[i.val]!)'
 else:
  imp='FAV24ScalarPacketTableV22039'
  ns0='RectangularH3.FA2039S.ScalarPacketTable2039'
  donorType='Donor'
  rowType='Row'
  valid='(rows[i.val]!).valid donors'
 data=[f'import {imp}',f'open {ns0}',
  f'namespace {m}', 'set_option maxRecDepth 100000',
  'set_option maxHeartbeats 15000000',
  f'def donors : Array {donorType} := {arr(encode_donor(donor[i]) for i in ids)}',
  f'def rows : Array {rowType} := '+arr('⟨'+','.join([
   *(str(row[k]) for k in ('a','b','c','r','s')),
   arr(remap[i] for i in indices(row)),arr(row['maxArm'])])+'⟩' for row in chunk),
  f'theorem all_checked : ∀i:Fin {num}, Row.check donors (rows[i.val]!) = true := by decide +kernel' if ns.family in ('76','329','809','41','6') else
    f'theorem all_checked : ∀i:Fin {num}, (rows[i.val]!).check donors = true := by decide +kernel',
  f'theorem all_valid : ∀i:Fin {num}, {valid} := fun i=>Row.check_sound donors (rows[i.val]!) (all_checked i)',
  '#print axioms all_checked','#print axioms all_valid',f'end {m}','']
 src='\n'.join(data).encode()
 module=m[:-4]+'V22039'
 fn=out/(module+'.lean')
 fn.write_bytes(src)
 manifest={'source':fn.name,'source_sha256':hashlib.sha256(src).hexdigest(),
 'status':'SOURCE ONLY; scalar integer table, no GridSpan or exact FA membership',
 'input_files':refs,'row_keys':[{k:row[k] for k in ('a','b','c','r','s')} for row in chunk],
 'unique_donor_source_indices':ids,'row_count':num,'donor_count':len(ids)}
 (out/(module+'.manifest.json')).write_text(json.dumps(manifest,indent=2)+'\n')
 print(fn.name,num,len(ids),manifest['source_sha256'])
