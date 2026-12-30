#!/usr/bin/env python3
"""SOURCE ONLY. Future uniform FA raw dependency intake, after exact standalone proof accepted.
No Lean import, raw scan, declaration replay, extraction, or numerical evaluation.
Inputs explicitly sealed by parent. Fail closed on unknown provider or excessive bounded raw inventory.
"""
from pathlib import Path
import argparse,hashlib,json,re
P=argparse.ArgumentParser();P.add_argument('workspace',type=Path);P.add_argument('recipe',type=Path);P.add_argument('fresh_output',type=Path);args=P.parse_args();R=args.workspace.resolve();out=args.fresh_output;assert not out.exists()
J=json.loads(args.recipe.read_text());D=R/'h3-dot-fa-lead';W=R/'h3-dot-fa-window';C=R/'h3-dot-integration-candidates';V=R/'h3-dot-integration-verified';G=R/'h3-dot-fa-graft2039'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def checked(path,h):
 p=R/path;assert p.is_file() and sha(p)==h,(path,h);return p
# Multi-root exact intake avoids separate scalar/group replay of their shared dependency closure.
root_records=J['roots'];assert root_records and len({x['root_fqn'] for x in root_records})==len(root_records)
root_modules={};root_fqns=[]
for rec in root_records:
 root=rec['root_module'];root_fqn=rec['root_fqn'];assert re.fullmatch(r'[A-Za-z0-9_.]+',root)
 # Exact original pure-shard validation theorems have a top-level namespace,
 # unlike original geometry roots. This allowlist accepts ONLY the sealed
 # arithmetic source shard's matching original all_valid/all_checked FQN.
 pure_root=re.fullmatch(r'(FAScalarBool(?:1451|869|76|329|809|41|6)Rows[0-9]{4}N[0-9]{3})2039\.(all_valid|all_checked)',root_fqn)
 if pure_root:
  assert re.fullmatch(re.escape(pure_root.group(1))+r'(?:V[0-9]+)?2039',root)
 else:assert root_fqn.startswith('RectangularH3.')
 rootpath=checked(rec['root_object'],rec['root_object_sha256']);rootsrc=checked(rec['root_source'],rec['root_source_sha256']);assert rootpath.name==root+'.olean' and rootsrc.name==root+'.lean'
 assert rec['actual_root_status'] in {'strict0_K0_exact_type0_typeK0','strict0_K0_exact_type0_no_declarations_in_type_audit'};evidence=rec['root_evidence'];assert len(evidence)>=4
 for p,h in evidence.items():checked(p,h)
 if root in root_modules:assert root_modules[root]['root_object_sha256']==rec['root_object_sha256'] and root_modules[root]['root_source_sha256']==rec['root_source_sha256']
 else:root_modules[root]=rec
 root_fqns.append(root_fqn)
# The explicit accepted-stage record list must include all actually imported own-name layers.
# F actual is scanned directly by existing RawFA tool; DP and generic/support are terminals
# pending precise original provider comparison in one-module-at-a-time bounded raw runs.
F=checked(J['F_object'],J['F_object_sha256']);assert F.name=='SelectedActualFiniteCore2039.olean'
assert J['F_object_sha256']=='3b491adc368b20f6ec6eb5bfbfc85b4bb49083de6dd2fea32236776effde060f'
terminal={};stages=[];required={'strict_exit=0','K_exit=0'}
labels={x['label'] for x in J['accepted_terminal_stages']};assert {'DP-A','DP-B','DP-C','support57','Packet64','GenericA','GenericB','GenericC'}<=labels
for s in J['accepted_terminal_stages']:
 d=R/s['stage_dir'];mp=checked(str((d/s['manifest']).relative_to(R)),s['manifest_sha256']);rows={}
 for l in mp.read_text().splitlines():
  h,n=l.split('  ',1);assert n not in rows;rows[n]=h;checked(str((d/n).relative_to(R)),h)
 obj=d/s['object'];assert obj.name in rows
 # Historical support57 has expected/generated lists outside workdir, but its
 # actual accepted manifest seals a copied source manifest that seals both names.
 if s.get('source_expected'):
  expected=checked(s['source_expected'],s['source_expected_sha256']);generated=checked(s['source_generated'],s['source_generated_sha256']);sm=d/s['source_manifest'];assert sm.name in rows
  sr={n:h for h,n in [l.split('  ',1) for l in sm.read_text().splitlines()]};assert sr[expected.name]==sha(expected) and sr[generated.name]==sha(generated)
 else:
  expected=d/s['expected'];generated=d/s['generated'];assert expected.is_file() and generated.is_file() and expected.name in rows and generated.name in rows
 states=set((d/'stage.status.txt').read_text().splitlines());assert required<=states
 if s['label'].startswith(('Packet','Generic')):assert {'exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}<=states
 elif s['label']=='support57':assert {'exact_type_exit=0','exact_type_K_exit=0'}<=states
 elif s['label'].startswith('DP-'):assert 'import_audit_K_exit=0' in states
 names=[n for n in expected.read_text().splitlines()+generated.read_text().splitlines() if n];assert len(names)==len(set(names)) and not set(names)&terminal.keys()
 for n in names:terminal[n]=str(obj.relative_to(R))
 stages.append({**s,'object_sha256':rows[obj.name],'own_names':len(names)})
# Optional immutable source version maps: old failed and new source names must remain
# exact, and no obsolete mapped module may occur in the chosen actual import graph.
obsolete=set();mapped=[]
for spec in J.get('immutable_module_maps',[]):
 mp=checked(spec['path'],spec['sha256']);data=json.loads(mp.read_text());old_names=set()
 for r in data['modules']:
  old=D/r['old'];new=D/r['new'];assert sha(old)==r['oldSHA'] and sha(new)==r['newSHA'],r['new']
  assert re.findall(r'^import\s+.+$',new.read_text(),re.M)==r['imports'],r['new']
  old_names.add(old.stem);obsolete.add(old.stem)
 mapped.append({'path':spec['path'],'sha256':spec['sha256'],'old_names':len(old_names)})
assert not set(root_modules)&obsolete,('obsolete original root module',set(root_modules)&obsolete)
# Bounded source-local graph, otherwise only exact existing external header inventories.
local={};ext=set();todo=list(root_modules)
while todo:
 n=todo.pop()
 if n in local or n in ext:continue
 choices=[(base/(n+'.lean'),base/(n+'.olean')) for base in [D,W] if (base/(n+'.lean')).is_file() and (base/(n+'.olean')).is_file()]
 if not choices:ext.add(n);continue
 if len(choices)>1:assert all(sha(o)==sha(choices[0][1]) and sha(s)==sha(choices[0][0]) for s,o in choices)
 source,obj=choices[0];imports=[x for line in re.findall(r'^import\s+(.+)$',source.read_text(),re.M) for x in line.split()];local[n]={'object':str(obj.relative_to(R)),'source':str(source.relative_to(R)),'object_sha256':sha(obj),'source_sha256':sha(source),'bytes':obj.stat().st_size,'source_imports':imports};todo+=imports
for root,rec in root_modules.items():assert local[root]['object_sha256']==rec['root_object_sha256'] and local[root]['source_sha256']==rec['root_source_sha256']
assert not set(local)&obsolete,('obsolete mapped original module in actual route',set(local)&obsolete)
project={};inventories=J.get('external_header_inventories',['FA-helper-import-closure.json','FA-small-packet-import-closure.json','FA-packet-quotient-import-closure.json','FA-receiver-assembly-import-closure.json'])
for n in inventories:
 data=json.loads((C/n).read_text());assert not data['unknown_project'],n
 for k,v in data['project'].items():
  if k in project:assert Path(project[k]['path'])==Path(v['path']) or sha(Path(project[k]['path']))==sha(Path(v['path'])),k
  else:project[k]=v
isstd=lambda n:n in {'Init','Std','Lean','Mathlib','Batteries','Qq','Aesop','Cli','ProofWidgets','ImportGraph'} or n.startswith(('Mathlib.','Lean.','Init.','Std.','Batteries.','Qq.','Aesop.','Cli.','ProofWidgets.','ImportGraph.'))
std={x for x in ext if isstd(x)};todo=[x for x in ext if not isstd(x)];orig={};missing=set()
while todo:
 n=todo.pop()
 if n in orig or n in missing:continue
 if n not in project:missing.add(n);continue
 v=project[n];p=Path(v['path']);assert p.is_file(),p;orig[n]={'object':str(p.relative_to(R)),'object_sha256':sha(p),'bytes':p.stat().st_size,'actual_header_imports':v['imports']}
 for x in v['imports']:
  if isstd(x):std.add(x)
  else:todo.append(x)
if missing:raise SystemExit('Missing exact existing provider/header inventory; no broad scan or fetch: '+','.join(sorted(missing)))
assert set(local).isdisjoint(orig);allp={**local,**orig};size=sum(x['bytes'] for x in allp.values());assert size<=int(J.get('max_provider_bytes',200_000_000)),('bounded raw inventory cap',size)
summary={'status':'SOURCE/HEADER inventory only. No exact raw closure yet. Must verify source imports against actual headers, literal compare reached terminals to corresponding accepted objects, verify generated recursors exact/kernel defeq, and actual imported preflight all remaining external names. No new proof acceptance.','roots':root_fqns,'root_exact_records':root_records,'immutable_module_maps':mapped,'obsolete_mapped_imports':0,'local_source_modules':local,'original_reachable_modules':orig,'standard_direct_names':sorted(std),'local_count':len(local),'original_count':len(orig),'total_provider_count':len(allp),'provider_bytes':size,'accepted_F_object':str(F.relative_to(R)),'accepted_F_sha256':sha(F),'accepted_terminal_stages':stages,'accepted_terminal_names':len(terminal)}
files={'provider-census.json':json.dumps(summary,indent=2)+'\n','providers.relative.tsv':'module\tobject_relative\tsha256\tbytes\n'+''.join(f'{n}\t{x["object"]}\t{x["object_sha256"]}\t{x["bytes"]}\n' for n,x in sorted(allp.items())),'providers.absolute.txt':''.join(str(R/x['object'])+'\n' for n,x in sorted(allp.items())),'accepted-terminal-map.tsv':''.join(f'{n}\t{p}\n' for n,p in sorted(terminal.items())),'roots.txt':'\n'.join(root_fqns)+'\n'}
out.mkdir()
for n,s in files.items():(out/n).write_text(s)
print(json.dumps({k:summary[k] for k in ['status','roots','total_provider_count','provider_bytes','accepted_terminal_names']},indent=2))
