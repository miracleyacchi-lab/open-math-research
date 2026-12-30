#!/usr/bin/env python3
"""SOURCE ONLY future exact post-census integration metadata.

Prepare bounded raw compare maps and selected/generated census inputs from
an actual original closure log. The second seal phase consumes actual
literal comparison logs, not assumptions. No Lean/import/check replay.
"""
import argparse,hashlib,json,re
from collections import defaultdict
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()

def sealed(p,h):
    b=p.read_bytes()
    if sha(b)!=h:raise ValueError(f'SHA mismatch {p.name}')
    return b

def names(lines):return [x for x in lines.splitlines() if x]

def write_manifest(out):
    files=[p for p in sorted(out.rglob('*')) if p.is_file()]
    (out/'SOURCE.sha256').write_text(''.join(f'{sha(p.read_bytes())}  {p.relative_to(out)}\n' for p in files))

def write_json(p,d):p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')

def raw_ok(text):
    if not re.search(r'^monitored_exit=0(?:\s|$)',text,re.M):raise ValueError('Actual bounded raw command did not finish successfully')

def prep(args):
    W=args.workspace.resolve(); I=json.loads(sealed(args.inventory,args.inventory_sha256)); log=sealed(args.raw_log,args.raw_log_sha256).decode();raw_ok(log)
    original={**I['original_reachable_modules'],**I['local_source_modules']}; pmap={}
    for m,r in original.items():
        p=(W/r['object']).resolve(); assert p.is_relative_to(W) and p not in pmap
        assert len(sealed(p,r['object_sha256']))==r['bytes']
        pmap[p]=(m,r)
    headers={}; selected={}; baseF={}; pending={}; missing=set(); conflicts=set(); roots={}; total=None
    for line in log.splitlines():
        f=line.split('\t'); kind=f[0]
        if kind=='HEADER':
            assert len(f)==3; p=Path(f[1]).resolve(); assert p not in headers and p in pmap
            headers[p]=f[2].split(',') if f[2] else []
        elif kind=='NODE':
            assert len(f)==5 and f[1] not in selected and f[3] not in ('axiom','quot'); selected[f[1]]={'norm':f[2],'kind':f[3],'provider':str(Path(f[4]).resolve())}
        elif kind in ('BASE_F','BASE_DP'):
            assert len(f)==6; n=f[1]
            rec={'tag':f[2],'kind':f[3],'original':str(Path(f[4]).resolve()),'actual':str(Path(f[5]).resolve())}
            if kind=='BASE_F':assert n not in baseF; baseF[n]=rec
            else:assert n not in pending; pending[n]=rec
        elif kind=='MISSING':assert len(f)==2;missing.add(f[1])
        elif kind=='PROVIDER_CONFLICT':assert len(f)==5; conflicts.add(f[1])
        elif kind=='ROOT':assert len(f)>=4 and f[1] not in roots;roots[f[1]]={'provider':str(Path(f[2]).resolve()),'raw_type_first_line':'\t'.join(f[3:])}
        elif kind=='TOTAL_VISITED':assert total is None and len(f)==2;total=int(f[1])
    assert set(headers)==set(pmap) and set(roots)==set(I['roots'])
    reached=set(selected)|set(baseF)|set(pending)|missing
    assert total==len(reached)==len(selected)+len(baseF)+len(pending)+len(missing)
    why=conflicts&reached
    if why:raise ValueError('Reached provider conflict: '+','.join(sorted(why)))
    assert all(r['tag']=='EXACT_LITERAL' for r in baseF.values())
    assert all(r['tag']=='PENDING_LITERAL_COMPARE' for r in pending.values())
    assert all(Path(r['original']) in pmap for r in [*baseF.values(),*pending.values()])
    assert all(Path(r['provider']) in pmap for r in selected.values())
    for p,(m,r) in pmap.items():
        # Raw imported header must match exact historic header. Source-local
        # Lean objects prepend the two implicit Init (existing actual header
        # convention); compare exact ordered NON-implicit explicit imports.
        got=headers[p]
        if 'actual_header_imports' in r:
            assert got==r['actual_header_imports'],(m,got,r['actual_header_imports'])
        else:
            assert got==['Init','Init']+r['source_imports'] or got==r['source_imports'],(m,got,r['source_imports'])
    # External candidates: inspect exact existing name index union, not just
    # a namespace heuristic. Absence from historic index is NOT evidence of
    # standard membership. Actual imported env preflight remains mandatory.
    hits=defaultdict(set); index_records=[]
    for spec in args.index:
        h,p=spec.split(':',1); path=(W/p).resolve(); assert path.is_relative_to(W)
        text=sealed(path,h).decode(); current=None
        for line in text.splitlines():
            kind,n=line.split('\t',1)
            if kind=='FILE':current=n
            elif kind=='DECL' and n in missing: assert current; hits[n].add(current)
        index_records.append({'path':str(path.relative_to(W)),'sha256':h})
    expected_indices={'FB-helper-actual-project-declaration-index.txt':'f87e98ac52eb790b497115f66ac70800502c08c955fb05365bc9781b3b1c09ed',
      'FB-helper-additional-project-declaration-index.txt':'41de577ac26114290657472f45a1e55e422fd489e37528ae0d2d819325128e31',
      'finite-direct-supplemental-declaration-index.txt':'d3282b2c3dff570c4827c6b7ec6def0ff72579479bc0e6327975bd476171fc69'}
    assert len(index_records)==3 and {Path(x['path']).name:x['sha256'] for x in index_records}==expected_indices, 'Need all three exact actual historical project name indices'
    known_proj={n:sorted(p) for n,p in hits.items()}; suspicious=sorted(n for n in missing if n.startswith('RectangularH3.') and n not in known_proj)
    groups=defaultdict(dict)
    allowed={str((W/r['stage_dir']/r['object']).resolve()) for r in I['accepted_terminal_stages']}
    for n,r in pending.items():
        assert r['actual'] in allowed
        groups[r['actual']][n]=r['original']
    out=args.output;out.mkdir(parents=True,exist_ok=False)
    (out/'selected-names.txt').write_text(''.join(n+'\n' for n in sorted(selected)))
    (out/'external-names.txt').write_text(''.join(n+'\n' for n in sorted(missing)))
    comparison=[]
    for i,(actual,rs) in enumerate(sorted(groups.items()),1):
        target=f'terminal-{i:02d}.compare.tsv';p=out/target; p.write_text(''.join(f'{n}\t{rs[n]}\n' for n in sorted(rs)))
        comparison.append({'map':target,'map_sha256':sha(p.read_bytes()),'actual_object_relative':str(Path(actual).relative_to(W)),'actual_object_sha256':sha(Path(actual).read_bytes()),'names':len(rs)})
    outmeta={'status':'SOURCE ONLY exact raw census metadata; actual terminal comparisons and generated raw graph not yet sealed; actual imported ext preflight mandatory',
       'inventory_sha256':args.inventory_sha256,'raw_census_sha256':args.raw_log_sha256,'selected_count':len(selected),'selected':selected,'baseF':baseF,'pending_terminal_count':len(pending),'terminal_groups':comparison,'missing_count':len(missing),
       'known_project_name_hits':known_proj,'suspicious_project_prefix_unresolved':suspicious,'historical_index_identity':index_records,
       'root_names':sorted(roots),'root_types_raw':roots,'headers_verified':len(headers),'unreached_provider_conflicts':len(conflicts-why)}
    write_json(out/'RAW-PREP.json',outmeta);write_manifest(out)
    print(json.dumps({k:outmeta[k] for k in ['status','selected_count','pending_terminal_count','missing_count','headers_verified','known_project_name_hits','suspicious_project_prefix_unresolved']},indent=2))

def seal(args):
    W=args.workspace.resolve(); prepdir=args.prep_file.parent
    P=json.loads(sealed(args.prep_file,args.prep_sha256));
    # Never seal a known missing project declaration as an external. A later
    # actual import-only gate must establish EVERY unresolved external name.
    assert not P['known_project_name_hits'] and not P['suspicious_project_prefix_unresolved']
    graph=sealed(args.generated_graph,args.generated_graph_sha256).decode();raw_ok(graph)
    nodes={};gens={};count=None
    for l in graph.splitlines():
        f=l.split('\t')
        if f[0]=='NODE':assert len(f)==5 and f[1] not in nodes;nodes[f[1]]={'norm':f[2],'kind':f[3],'provider':str(Path(f[4]).resolve())}
        elif f[0]=='GEN':assert len(f)==5 and f[1] not in gens;gens[f[1]]={'norm':f[2],'parent':f[3],'kind':f[4]}
        elif f[0]=='COUNT':assert len(f)==2 and count is None;count=int(f[1])
    assert nodes==P['selected'] and count==len(nodes) and not set(nodes)&set(gens)
    assert all(g['parent'] in nodes and nodes[g['parent']]['kind']=='inductive' for g in gens.values())
    # Input compare spec explicitly links log SHA to the exact split map,
    # and checked output must enumerate EXACT expected triples with zero
    # mismatch, not merely a claimed status or count.
    spec=json.loads(sealed(args.comparisons,args.comparisons_sha256)); bymap={x['map']:x for x in spec};assert len(bymap)==len(spec)==len(P['terminal_groups'])
    reports=[]; seen=set()
    for r in P['terminal_groups']:
        x=bymap[r['map']];mp=prepdir/r['map'];wanted={n:str(Path(p).resolve()) for n,p in (l.split('\t') for l in sealed(mp,r['map_sha256']).decode().splitlines())}
        actual=(W/r['actual_object_relative']).resolve();sealed(actual,r['actual_object_sha256']);source=(W/x['log']).resolve();assert source.is_relative_to(W)
        txt=sealed(source,x['sha256']).decode();raw_ok(txt); done=set();ct=None
        for line in txt.splitlines():
            f=line.split('\t')
            if f[0]=='COMPARE':
                assert len(f)==6 and f[1] not in seen and f[1] not in done and f[2]=='EXACT_LITERAL'
                assert f[1] in wanted and str(Path(f[4]).resolve())==wanted[f[1]] and Path(f[5]).resolve()==actual
                done.add(f[1])
            elif f[0]=='COMPARE_TOTAL':assert len(f)==3 and ct is None and f[2]=='mismatches=0';ct=int(f[1])
        assert ct==len(done)==len(wanted)==r['names'] and done==wanted.keys()
        seen|=done; reports.append({'map':r['map'],'map_sha256':r['map_sha256'],'log':x['log'],'log_sha256':x['sha256'],'actual_object_sha256':r['actual_object_sha256'],'names':len(done)})
    assert len(seen)==P['pending_terminal_count']
    target={'status':'SOURCE ONLY raw graph/terminal identity audit complete using actual read-only logs. Actual import preflight of all external names and strict/K/type/recursor postchecks still REQUIRED.', 'selected_raw_graph_sha256':args.generated_graph_sha256,
       'reached_original_conflicts':0,'pending_project_names':0,'terminal_identity_mismatches':0,'terminal_identity_pending':0,
       'actual_raw_reports_sha256':{'raw_census':P['raw_census_sha256'],'raw_prep':args.prep_sha256,'compare_spec':args.comparisons_sha256,'generated_graph':args.generated_graph_sha256,'raw_comparisons':reports},
       'new_selected_count':len(nodes),'generated_count':len(gens),'existing_F_literal_count':len(P['baseF']),'existing_other_literal_count':len(seen),
       'remaining_external_count_PENDING_ACTUAL_IMPORT':P['missing_count'],'raw_recinfo_note':'Literal raw level/type/family check plus prior actual generated recursor postcheck, and future selected exact checked builder verifies generated and selected recursors; no new raw proof replay.'}
    out=args.output;out.mkdir(parents=True,exist_ok=False);write_json(out/'TERMINAL-IDENTITY-REPORT.json',target);write_manifest(out);print(json.dumps(target,indent=2))

def main():
    p=argparse.ArgumentParser(description=__doc__); sub=p.add_subparsers(dest='phase',required=True)
    a=sub.add_parser('prep');a.add_argument('--workspace',type=Path,required=True);a.add_argument('--inventory',type=Path,required=True);a.add_argument('--inventory-sha256',required=True);a.add_argument('--raw-log',type=Path,required=True);a.add_argument('--raw-log-sha256',required=True);a.add_argument('--index',action='append',default=[],help='SHA:workspace-relative path, all three exact actual project name indices');a.add_argument('--output',type=Path,required=True);a.set_defaults(run=prep)
    a=sub.add_parser('seal');a.add_argument('--workspace',type=Path,required=True);a.add_argument('--prep-file',type=Path,required=True);a.add_argument('--prep-sha256',required=True);a.add_argument('--generated-graph',type=Path,required=True);a.add_argument('--generated-graph-sha256',required=True);a.add_argument('--comparisons',type=Path,required=True);a.add_argument('--comparisons-sha256',required=True);a.add_argument('--output',type=Path,required=True);a.set_defaults(run=seal)
    n=p.parse_args();n.run(n)
if __name__=='__main__':main()
