#!/usr/bin/env python3
"""Exact bounded joint W1313 unconditional original GridSpan roots terminal compare/family graph only. No literal row evaluation.
Read original serialized declarations/headers only, bounded core Lean --run.
No target project import, addDecl, proof replay, numerical eval or extraction.
"""
import argparse,csv,fcntl,hashlib,json,re,resource,shutil,subprocess,sys
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
RAW_PINS={'h3-dot-fa-graft2039/RawFA1335SelectedAgainstBase2039-v2.lean':'09c85b80aa9be3d96cda675d653779743bba289d887c175d6e2a3f2f77de14ac','h3-dot-fa-graft2039/RawFA1335DPTerminalsIdentity2039-v2.lean':'2b3e2a5c6332739ebd9122a21ac7be05c1317a5d82eef2d2c33944415f797a15','h3-dot-fa-graft2039/RawFA1335GeneratedFamilyCensus2039.lean':'8743f2ed0a3c0a016f07b248843b3cdeaa51ef330483acffac02a65f045fc336','h3-dot-integration-candidates/run_monitored.py':'30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'}

def path_under(base,p):
    x=(base/p).resolve();assert x.is_relative_to(base.resolve()),(base,p);return x

def sealed(p,h):
    b=p.read_bytes();assert sha(b)==h,(p,'SHA');return b

def manifest_verify(manifest,h):
    rows={};base=manifest.parent.resolve()
    for l in sealed(manifest,h).decode().splitlines():
        m=re.fullmatch(r'([a-f0-9]{64})  (.+)',l);assert m,(manifest,l); hh,n=m.groups();p=path_under(base,n);assert p!=manifest.resolve() and n not in rows;sealed(p,hh);rows[n]=hh
    return rows

def manifest_write(out):
    p=out/'RAW-ONLY.sha256';assert not p.exists();files=sorted(x for x in out.iterdir() if x.is_file());p.write_text(''.join(f'{sha(x.read_bytes())}  {x.name}\n' for x in files))

def mem_available_kib():return int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--phase',choices=['census','compare'],required=True)
    p.add_argument('--inventory-dir',type=Path,required=True);p.add_argument('--inventory-seal',type=Path,required=True);p.add_argument('--inventory-seal-sha256',required=True)
    p.add_argument('--prep-dir',type=Path);p.add_argument('--prep-manifest-sha256');p.add_argument('--output',type=Path,required=True)
    p.add_argument('--timeout-s',type=int,default=60);p.add_argument('--cap-mib',type=int,choices=[1024,1536],default=1536)
    p.add_argument('--authorization',required=True,choices=['actual-w1313-original-roots-accepted-and-parent-approved'])
    n=p.parse_args();R=n.workspace.resolve();I=n.inventory_dir.resolve();W=n.output.resolve();assert I.is_relative_to(R) and W.is_relative_to(R) and not W.exists();assert 10<=n.timeout_s<=120
    for x,h in RAW_PINS.items():sealed(path_under(R,x),h)
    # Seal must be in inventory dir, with direct relative filenames. Exact
    # source/header inventory and root evidence is required before raw read.
    assert n.inventory_seal.resolve().parent==I
    rows=manifest_verify(n.inventory_seal,n.inventory_seal_sha256)
    required={'provider-census.json','providers.relative.tsv','providers.absolute.txt','accepted-terminal-map.tsv','roots.txt','LOCAL-ACTUAL-PROVIDER-MANIFESTS.json'};assert required<=rows.keys()
    J=json.loads((I/'provider-census.json').read_text());assert 'No exact raw closure yet' in J['status']
    exact_ranks={110:44,111:45,113:48,114:49,115:51,116:52,117:54,118:55,120:58,121:60,122:62,125:68,127:72,128:74,129:77}
    allowed={f'RectangularH3.FA2039S.R{r}Incidence2039.grid_r{r}' for r in exact_ranks}
    assert J['roots'] and len(J['roots'])==len(set(J['roots'])) and set(J['roots'])<=allowed and J['accepted_terminal_names']==4791 and len(J['accepted_terminal_stages'])==22
    for q in J['root_exact_records']:
        assert q['actual_root_status'] in {'strict0_K0_exact_type0_typeK0','strict0_K0_exact_type0_no_declarations_in_type_audit'}
        for rel,h in q['root_evidence'].items():sealed(path_under(R,rel),h)
    local=json.loads((I/'LOCAL-ACTUAL-PROVIDER-MANIFESTS.json').read_text());assert len(local)==J['local_count'] and set(local)==set(J['local_source_modules'])
    for name,x in local.items():
        v=J['local_source_modules'][name];assert x['source_sha256']==v['source_sha256'] and x['object_sha256']==v['object_sha256']
        manifest_verify(path_under(R,x['manifest']),x['sha256'])
    rootnames=[x for x in (I/'roots.txt').read_text().splitlines() if x];assert rootnames==J['roots']
    # Every root is pinned original GridSpan of the approved W1313 manifest.
    assert set(rootnames)=={q['root_fqn'] for q in J['root_exact_records']}
    for q in J['root_exact_records']:
        mt=re.fullmatch(r'RectangularH3\.FA2039S\.R([0-9]+)Incidence2039\.grid_r\1',q['root_fqn']);assert mt;rr=int(mt.group(1));assert rr in exact_ranks and q['root_type']==f'RectangularH3.GridSpan 13 13 {exact_ranks[rr]} {rr}'
        assert q['root_module']==f'FAV24R{rr}IncidenceGrid2039' and q['actual_root_status']=='strict0_K0_exact_type0_typeK0'
        sealed(path_under(R,q['root_object']),q['root_object_sha256']);sealed(path_under(R,q['root_source']),q['root_source_sha256'])
    nn=[x for x in J['accepted_terminal_stages'] if x['label']=='R192R207Stage001'];assert len(nn)==1 and nn[0]['object_sha256']=='c8a4c1d81024148356addfc0e5abd5688d5106685df038be6b3a7ec390daa36d' and nn[0]['manifest_sha256']=='cc3f6162594b967dbcacc94ce4d5245db036e1b32ad4a4b32302b9914e93f0d5'
    assert set((path_under(R,nn[0]['stage_dir'])/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'}
    f=path_under(R,J['accepted_F_object']);sealed(f,J['accepted_F_sha256'])
    for x in J['accepted_terminal_stages']:
        stage=path_under(R,x['stage_dir']);accepted=manifest_verify(stage/x['manifest'],x['manifest_sha256']);assert x['object'] in accepted;assert accepted[x['object']]==x['object_sha256']
        assert {'strict_exit=0','K_exit=0'}<=set((stage/'stage.status.txt').read_text().splitlines())
    inv=[];resolved=[];total=0
    for z in csv.DictReader((I/'providers.relative.tsv').read_text().splitlines(),delimiter='\t'):
        # Keep exact archived literal route for raw provider ordering. Check
        # its symlink-resolved target separately, within authorized workspace.
        obj=path_under(R,z['object_relative']);size=int(z['bytes']);assert len(sealed(obj,z['sha256']))==size;inv.append(str(R/z['object_relative']));resolved.append(str(obj));total+=size
    assert sorted(inv)==sorted((I/'providers.absolute.txt').read_text().splitlines());assert total==J['provider_bytes'] and total<=100_000_000
    assert len(inv)==J['total_provider_count']<=160 and len(set(inv))==len(inv)==len(set(resolved))
    prep=None
    if n.phase=='compare':
        assert n.prep_dir and n.prep_manifest_sha256
        prep=n.prep_dir.resolve();assert prep.is_relative_to(R);pr=manifest_verify(prep/'SOURCE.sha256',n.prep_manifest_sha256);assert {'RAW-PREP.json','selected-names.txt','external-names.txt'}<=pr.keys();P=json.loads((prep/'RAW-PREP.json').read_text())
        assert not P['known_project_name_hits'] and not P['suspicious_project_prefix_unresolved'];assert P['inventory_sha256']==rows['provider-census.json'];assert len(P['terminal_groups'])<=22
    # All read-only gates done before creating output or acquiring shared lock.
    assert n.phase=='compare'
    assert P['selected_count']==len(P['selected']) and sum(x['names'] for x in P['terminal_groups'])==P['pending_terminal_count']
    assert set(P['root_names'])==set(rootnames)
    assert P['inventory_sha256']==rows['provider-census.json']
    floor=1717986918
    reserve=8*1024*1024
    max_compare_log=768*1024
    max_family_log=2*1024*1024
    overall_log_cap=6*1024*1024
    lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    assert mem_available_kib()>=3145728 and shutil.disk_usage(R).free>=floor+reserve
    W.mkdir(parents=True);cfg={'phase':n.phase,'cap_mib':n.cap_mib,'max_compare_log_bytes':max_compare_log,'max_family_log_bytes':max_family_log,'overall_log_cap_bytes':overall_log_cap,'required_free_before_start_bytes':floor+reserve,'disk_floor_bytes':floor,'timeout_s':n.timeout_s,'mem_available_kib':mem_available_kib(),'free_disk_bytes':shutil.disk_usage(R).free,'inventory_seal_sha256':n.inventory_seal_sha256,'prep_manifest_sha256':n.prep_manifest_sha256,'raw_tool_sha256':RAW_PINS,'scope':'ReadModuleData only. No target project import, addDecl, original or selected proof replay, arithmetic evaluation.'};(W/'resource-gate.json').write_text(json.dumps(cfg,indent=2)+'\n')
    B=R/'h3-dot-base-recovery/base/v';monitor=R/'h3-dot-integration-candidates/run_monitored.py';G=R/'h3-dot-fa-graft2039'
    def run(tool,args,name):
        assert mem_available_kib()>=3145728 and shutil.disk_usage(R).free>=floor+overall_log_cap+1024*1024
        logfile=W/(name+'.log');status=W/(name+'.status.txt')
        cap=max_family_log if name=='generated-family-graph' else max_compare_log
        def limit_output():
            _,hard=resource.getrlimit(resource.RLIMIT_FSIZE)
            assert hard==resource.RLIM_INFINITY or hard>=cap
            resource.setrlimit(resource.RLIMIT_FSIZE,(cap,cap))
        cmd=['bash','-c','cd "$1";source env65.sh;shift;exec "$@"','raw-only',str(B),sys.executable,str(monitor),str(n.timeout_s),'lean','-j1','-M'+str(n.cap_mib),'--run',str(G/tool),*[str(x) for x in args]]
        print('raw-only bounded phase',name,flush=True)
        with logfile.open('x') as out:rc=subprocess.run(cmd,cwd=W,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limit_output).returncode
        status.write_text(f'raw_exit={rc}\n'); print('raw_exit',rc,flush=True)
        assert logfile.stat().st_size<=cap and sum(p.stat().st_size for p in W.glob('*.log'))<=overall_log_cap and shutil.disk_usage(R).free>=floor
        if rc!=0:manifest_write(W);raise SystemExit(rc or 6)
        assert re.search(r'^monitored_exit=0(?:\s|$)',logfile.read_text(),re.M)
        return logfile
    try:
        if n.phase=='census':
            run('RawFA1335SelectedAgainstBase2039-v2.lean',[I/'roots.txt',I/'providers.absolute.txt',f,I/'accepted-terminal-map.tsv',R],'raw-census')
        else:
            reports=[]
            for i,x in enumerate(P['terminal_groups'],1):
                mp=prep/x['map'];sealed(mp,x['map_sha256']);obj=path_under(R,x['actual_object_relative']);sealed(obj,x['actual_object_sha256'])
                log=run('RawFA1335DPTerminalsIdentity2039-v2.lean',[mp,obj],f'terminal-{i:02}-literal-compare')
                txt=log.read_text();assert re.search(rf'^COMPARE_TOTAL\t{x["names"]}\tmismatches=0$',txt,re.M),'Actual raw comparison mismatch, stop before further stage'
                reports.append({'map':x['map'],'log':str(log.relative_to(R)),'sha256':sha(log.read_bytes())})
            (W/'COMPARISON-SPEC.json').write_text(json.dumps(reports,indent=2)+'\n')
            run('RawFA1335GeneratedFamilyCensus2039.lean',[prep/'selected-names.txt',I/'providers.absolute.txt'],'generated-family-graph')
    except BaseException:
        if not (W/'RAW-ONLY.sha256').exists():manifest_write(W)
        raise
    manifest_write(W)
    print('RAW ONLY complete, manifest',sha((W/'RAW-ONLY.sha256').read_bytes()),'; no selected proof checked',flush=True)
if __name__=='__main__':main()
