from pathlib import Path
import hashlib,json,runpy,subprocess,sys,re
R=Path(__file__).resolve().parents[2];G=R/'h3-dot-fa-graft2039';D=R/'h3-dot-fa-lead'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=G/'fast-aggregate-V3-actual-source-header-intake-recipe2039-v1.json'; assert sha(p)=='dea6b3f36c1be25a75331beccb5028ec2b2b80c94202bc0246bce601b8cf7a0d';J=json.loads(p.read_text())
W=R/'h3-dot-integration-verified/fa-fast-aggregate-selected-stage001-2039-v1';m=W/'UNIFORM-STAGE-ACCEPTED.sha256'; mh='d7ee366ab6fdb521beda5b4af6a8d10fd5ef7a46393d221b0d0ab828f9154d07';assert sha(m)==mh
entries={}
for l in m.read_text().splitlines():
 h,n=l.split('  ',1);f=(W/n).resolve();assert f.is_relative_to(W.resolve()) and n not in entries and sha(f)==h;entries[n]=h
assert set((W/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
obj='SelectedActualFAFastAggregateStage0012039.olean';assert entries[obj]=='06a8b1e95f21958d07f9a26a33b581bb78f6f0b0f6d4f67e5104439b924bbe07'
names=(W/'expected-new.txt').read_text().splitlines()+(W/'generated-extras.txt').read_text().splitlines();assert len(set(names))==62
J['accepted_terminal_stages'].append({'label':'FastAggregate001','stage_dir':str(W.relative_to(R)),'manifest':m.name,'manifest_sha256':mh,'object':obj,'expected':'expected-new.txt','generated':'generated-extras.txt','actual_own_names':62,'actual_object_sha256':entries[obj]})
receipt=runpy.run_path(str(G/'final-scalar-v16-intake-source2039-v1/prepare_actual_scalar_v16_recipe2039.py'))['original_receipt']
base='RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable.'
specs=[('FAV24ScalarColorTableBridgeV282039',base+'grid_of_color_row','∀ (T : Array Donor) (F : ScalarPacketTable2039.Row), Row.valid T F → GridSpan F.a F.b F.c F.r','a91e7f3943dee7b539169afd86e0e9bc442506cd9718d98d2ec41eeb584914d2','7c4df9e941df4494cdf5e4e30dbd8e659098e512c5807aad80c29782c9eb656e'),('FAV24ScalarColorCheckV52039',base+'Row.check_sound','∀ (T : Array Donor) (F : ScalarPacketTable2039.Row), Row.check T F = true → Row.valid T F','5d2b7ef03ee8075af110645f338b9d43413d347033de6b048533b559563d75df','8c4f15c29ab7d4aa9081d170ba151da8dc85654600a981f62102e2d8d1cd50fe')]
roots=[]
for mod,fqn,typ,oh,sh in specs:
 x=receipt(D,mod,fqn,typ);assert x['root_object_sha256']==oh and x['root_source_sha256']==sh;x['root_object']=str((D/(mod+'.olean')).relative_to(R));x['root_source']=str((D/(mod+'.lean')).relative_to(R));x['root_evidence']={str((D/k).relative_to(R)):v for k,v in x.pop('local_evidence').items()};roots.append(x)
assert specs[0][1] in (D/('Check'+specs[0][0]+'.log')).read_text() and 'GridSpan F.a F.b F.c F.r' in (D/('Check'+specs[0][0]+'.log')).read_text();assert specs[1][1] in (D/('Check'+specs[1][0]+'.log')).read_text() and 'Row.check T F = true → Row.valid T F' in (D/('Check'+specs[1][0]+'.log')).read_text()
final=D/'FA-ColorFinalActualProducerV28-2039.json'; fh='e5ec3ed247dbb9f29eb5e4082d0c6c703acc3b2f8f409b654df192b723be7449';assert sha(final)==fh; F=json.loads(final.read_text());actual=[]
for x in list(F['modules'])+list(F['previousDependencyPins']):
 mod=x['module'];assert sha(D/(mod+'.lean'))==x['sourceSHA'] and sha(D/(mod+'.olean'))==x['objectSHA'];p=D/(mod+'.PASS');assert p.is_file()
 for line in p.read_text().splitlines():
  h,n=line.split('  ',1);assert sha(D/n)==h
 assert (D/(mod+'.K.log')).read_text().strip()=='replaying '+mod and all((D/(mod+k)).read_text().split()[1]=='0' for k in ['.strict.stats','.K.stats']); chk='Check'+mod
 assert (D/(chk+'.stats')).read_text().split()[1]=='0'
 for line in (D/(chk+'.PASS')).read_text().splitlines():
  h,n=line.split('  ',1);assert sha(D/n)==h
 actual.append({'module':mod,'source_sha256':x['sourceSHA'],'object_sha256':x['objectSHA'],'pass_sha256':sha(p),'exact_type_receipt_sha256':sha(D/(chk+'.PASS')),'status':'strict/K/type actual receipts verified; no proofs replayed'})
J['immutable_module_maps'].append({'path':str((D/'FA-ColorTableV5-immutable-source-DAG.json').relative_to(R)),'sha256':'537cb3d511561f0ec4f766e589ac743187d58a2b98af3de0b8ec9fef51c75282'})
other_maps=[]
for name,h in [('FA-ColorProbeSplitV9-immutable-source-DAG.json','d1d7f20eaec1c1b2d1b74345e7ce2c72655d5bd64f33e2950cc66ab7fa7f46c4'),('FA-ColorTransportV2-immutable-source-DAG.json','42f0249afb53c2524f95b5d484cb19ea14fa6fcd730ac2a3901a62380a2d8da3'),('FA-ColorProbeWrapperV12-immutable-source-DAG.json','eb2ed27f89e751a77d405d0a96aac600ed9aa8d170d50dcc95ade94d10ac571a')]:
 pp=D/name;assert sha(pp)==h;M=json.loads(pp.read_text());assert all(sha(D/(x['module']+'.lean'))==x['sourceSHA'] and sha(D/('Check'+x['module']+'.lean'))==x['typeSHA'] for x in M['modules']);other_maps.append({'path':str(pp.relative_to(R)),'sha256':h})
J['roots']=roots;J['actual_color_immutable_map']=dict(path=str(final.relative_to(R)),sha256=fh);J['actual_color_predecessor_receipts_NOT_EXTRA_ROOTS']=actual;J['actual_color_source_maps']=other_maps;J['accepted_original_terminal_names_excluding_F']=4011;J['status']='ACTUAL original ColorV28 grid_of_color_row and ColorCheckV5 Row.check_sound; source/header inventory only, exact earlier geometry terminals, no prior proofs or literal row eval.';J['max_provider_bytes']=100_000_000
out=G/'color-delta-V28-actual-source-header-intake-recipe2039-v1.json';assert not out.exists();out.write_text(json.dumps(J,indent=2,ensure_ascii=False)+'\n');print('recipe',sha(out))
