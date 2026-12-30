#!/usr/bin/env python3
"""SOURCE ONLY partition of an already acquired exact selected raw graph.

No Lean, no project import, no declaration check, no table evaluation. All
actual original type/value/level and generated-family identities, external
name preflight, proof checking and K remain required separately. Never replay
an already accepted imported terminal merely to plan a stage.
"""
import argparse, csv, hashlib, json, re
from collections import defaultdict
from pathlib import Path

sha=lambda b: hashlib.sha256(b).hexdigest()

def sealed(p,h):
    b=p.read_bytes()
    if sha(b)!=h: raise ValueError(f'SHA mismatch {p.name}')
    return b

def graph_from_text(text):
    nodes={}; generated={}; deps=defaultdict(set); families=defaultdict(set); count=None
    for line in text.splitlines():
        f=line.split('\t'); kind=f[0]
        if kind=='NODE':
            if len(f)!=5 or f[1] in nodes: raise ValueError('Bad duplicate NODE')
            nodes[f[1]]={'norm':f[2],'kind':f[3],'provider':f[4]}
        elif kind=='GEN':
            if len(f)!=5 or f[1] in generated: raise ValueError('Bad duplicate GEN')
            generated[f[1]]={'norm':f[2],'parent':f[3],'kind':f[4]}
        elif kind=='EDGE':
            if len(f)!=3: raise ValueError('Bad EDGE')
            deps[f[1]].add(f[2])
        elif kind=='FAMILY':
            if len(f)!=3: raise ValueError('Bad FAMILY')
            families[f[1]].add(f[2]); families[f[2]].add(f[1])
        elif kind=='COUNT':
            if len(f)!=2 or count is not None: raise ValueError('Bad duplicate COUNT')
            count=int(f[1])
    if count!=len(nodes) or not nodes or set(nodes)&set(generated): raise ValueError('Raw graph count/family overlap')
    if any(g['parent'] not in nodes or nodes[g['parent']]['kind']!='inductive' for g in generated.values()):
        raise ValueError('Raw generated parent must be selected inductive')
    if any(n not in nodes or not ds<=nodes.keys() for table in (deps,families) for n,ds in table.items()):
        raise ValueError('Raw graph contains unknown selected dependency')
    # Family edges are bidirectional even if raw extractor prints only one.
    adj={n: (deps[n]|families[n])-{n} for n in nodes}
    return nodes,generated,adj

def closure(roots,adj,stop=frozenset()):
    seen=set(); stack=list(roots)
    while stack:
        v=stack.pop()
        if v in seen or v in stop: continue
        if v not in adj: raise ValueError(f'Unknown root or forward terminal {v}')
        seen.add(v); stack.extend(adj[v]-seen-stop)
    return seen

def sccs(adj):
    # Iterative Kosaraju avoids recursion limit on long old-private chains.
    seen=set(); finish=[]
    for v in sorted(adj):
        if v in seen: continue
        seen.add(v); stack=[(v,iter(sorted(adj[v])))]
        while stack:
            x,it=stack[-1]
            for y in it:
                if y in seen: continue
                seen.add(y); stack.append((y,iter(sorted(adj[y])))); break
            else: finish.append(x); stack.pop()
    reverse=defaultdict(set)
    for x,ys in adj.items():
        for y in ys:reverse[y].add(x)
    groups=[]; membership={}
    for v in reversed(finish):
        if v in membership:continue
        i=len(groups); g=set(); stack=[v]; membership[v]=i
        while stack:
            x=stack.pop();g.add(x)
            for y in sorted(reverse[x]):
                if y not in membership:membership[y]=i;stack.append(y)
        groups.append(g)
    assert set(membership)==set(adj)
    return groups,membership

def partition(nodes,generated,adj,roots,provider_bytes,max_names,max_provider_bytes,max_stages):
    if len(set(roots))!=len(roots) or not roots or closure(roots,adj)!=set(nodes):
        raise ValueError('Every new selected NODE must be reachable from exact demanded roots')
    groups,membership=sccs(adj)
    child={i:{membership[y] for x in group for y in adj[x] if membership[y]!=i} for i,group in enumerate(groups)}
    extra=defaultdict(set)
    for n,g in generated.items():extra[membership[g['parent']]].add(n)
    specs=[]
    for i,g in enumerate(groups):
        names=g|extra[i]; norms={nodes[n]['norm'] if n in nodes else generated[n]['norm'] for n in names}
        if len(norms)!=len(names):raise ValueError(f'Unsplittable SCC private-normalization collision: {sorted(names)}')
        p={nodes[n]['provider'] for n in g}
        if len(names)>max_names or sum(provider_bytes[x] for x in p)>max_provider_bytes:
            raise ValueError(f'Atomic declaration family exceeds cap: {len(names)}, {sum(provider_bytes[x] for x in p)} bytes')
        specs.append((names,norms,p))
    # Only SCCs with all dependency SCCs already chosen may be next. Favor
    # candidates sharing already read providers in the current stage.
    stages=[]; chosen=set(); stage=[]; norms=set(); ncount=0; providers=set()
    while len(chosen)<len(groups):
        ready=[i for i in range(len(groups)) if i not in chosen and child[i]<=chosen]
        if not ready:raise AssertionError('Condensation cyclic')
        fits=[i for i in ready if not norms&specs[i][1] and ncount+len(specs[i][0])<=max_names and
              sum(provider_bytes[p] for p in providers|specs[i][2])<=max_provider_bytes]
        if not fits:
            if not stage:raise AssertionError('No fit for empty stage')
            stages.append(stage);stage=[];norms=set();ncount=0;providers=set();continue
        i=min(fits,key=lambda i:(sum(provider_bytes[p] for p in specs[i][2]-providers),-len(specs[i][2]&providers), min(groups[i])))
        stage.append(i);chosen.add(i);norms|=specs[i][1];ncount+=len(specs[i][0]);providers|=specs[i][2]
    if stage:stages.append(stage)
    if len(stages)>max_stages:raise ValueError('Selected graph needs too many bounded stages; do not silently enlarge caps')
    result=[]; prior=set(); earlier=set(); normAll=set()
    for j,stage in enumerate(stages):
        ss=set(stage); selected=set().union(*(groups[i] for i in stage)); gens=set().union(*(extra[i] for i in stage));
        names=selected|gens; norms={nodes[n]['norm'] if n in nodes else generated[n]['norm'] for n in names};assert len(names)==len(norms)
        assert not names&prior and all(child[i]<=earlier|ss for i in stage)
        # Maximal condensation SCCs in this stage. One root per maximal SCC
        # covers every component; demanded root preferred where available.
        nonmax=set().union(*(child[i]&ss for i in stage)); maximal=ss-nonmax; stage_roots=[]
        for i in sorted(maximal):
            cand=groups[i]; preferred=[x for x in roots if x in cand]
            if preferred:root=preferred[0]
            else:root=min(cand,key=lambda x:(nodes[x]['kind'] in ('ctor','recursor'),x))
            stage_roots.append(root)
        # Independently check exact closure restricted by all earlier names;
        # catches any missed family root, dependency edge or forward use.
        assert closure(stage_roots,adj,prior)==selected
        assert all(adj[n]<=selected|prior for n in selected)
        assert all(generated[g]['parent'] in selected for g in gens)
        p={nodes[n]['provider'] for n in selected}; size=sum(provider_bytes[x] for x in p)
        assert len(names)<=max_names and size<=max_provider_bytes
        result.append({'stage':j+1,'selected':sorted(selected),'generated':sorted(gens),'roots':stage_roots,'providers':sorted(p),
                       'provider_bytes':size,'scc_count':len(stage),'normalized_unique':len(norms),
                       'prior_new_names':len(prior),'normalized_names_reused_across_earlier_stages':len(norms&normAll)})
        prior|=names;normAll|=norms;earlier|=ss
    assert prior==set(nodes)|set(generated)
    return result

def selftest():
    # Synthetic graph only, tests correctness of scheduling and dynamic
    # private-name collision split; never reevaluate real old proof terms.
    text='\n'.join(['NODE\tA\tprivate_same\tdef\tp1','NODE\tB\tprivate_same\ttheorem\tp1',
                    'NODE\tC\tC\tinductive\tp2','NODE\tMkC\tMkC\tctor\tp2','GEN\tC.rec\tC.rec\tC\trecursor',
                    'NODE\tD\tD\ttheorem\tp3','EDGE\tB\tA','EDGE\tC\tB','FAMILY\tC\tMkC','EDGE\tD\tMkC','COUNT\t5'])
    n,g,a=graph_from_text(text); result=partition(n,g,a,['D'],{'p1':4,'p2':5,'p3':2},4,10,8)
    assert len(result)==3 and [x['selected'] for x in result]==[['A'],['B','C','MkC'],['D']]
    assert result[1]['generated']==['C.rec'] and result[1]['normalized_names_reused_across_earlier_stages']==1
    print('SYNTHETIC SCC/normalization/budget/root closure test PASS; no real proof graph or Lean evaluated')

def main():
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('--selftest',action='store_true')
    ap.add_argument('--workspace',type=Path); ap.add_argument('--graph',type=Path); ap.add_argument('--graph-sha256')
    ap.add_argument('--provider-inventory',type=Path); ap.add_argument('--provider-inventory-sha256')
    ap.add_argument('--roots',type=Path); ap.add_argument('--roots-sha256'); ap.add_argument('--expected-count',type=int); ap.add_argument('--expected-generated',type=int)
    ap.add_argument('--terminal-identity-report',type=Path); ap.add_argument('--terminal-identity-report-sha256')
    ap.add_argument('--output',type=Path); ap.add_argument('--max-names',type=int,default=120); ap.add_argument('--max-provider-bytes',type=int,default=50_000_000)
    ap.add_argument('--max-stages',type=int,default=64)
    args=ap.parse_args()
    if args.selftest:selftest();return
    required=[args.workspace,args.graph,args.graph_sha256,args.provider_inventory,args.provider_inventory_sha256,args.roots,args.roots_sha256,
              args.expected_count,args.terminal_identity_report,args.terminal_identity_report_sha256,args.output]
    if not all(required) or args.expected_generated is None:ap.error('Need exact SHA-sealed raw graph, inventory, roots, counts and terminal-identity report')
    W=args.workspace.resolve(); G=sealed(args.graph,args.graph_sha256); nodes,gens,adj=graph_from_text(G.decode())
    assert len(nodes)==args.expected_count and len(gens)==args.expected_generated
    roots=[s for s in sealed(args.roots,args.roots_sha256).decode().splitlines() if s]
    # Explicit future custodian report; not proof by JSON. All named actual raw
    # comparisons must be archived and verified. This planner never converts
    # missing or conflicting terminal identity into a new assumed dependency.
    identity=json.loads(sealed(args.terminal_identity_report,args.terminal_identity_report_sha256))
    assert identity.get('selected_raw_graph_sha256')==args.graph_sha256
    assert identity.get('reached_original_conflicts')==0 and identity.get('pending_project_names')==0 and identity.get('terminal_identity_mismatches')==0 and identity.get('terminal_identity_pending')==0
    assert identity.get('actual_raw_reports_sha256'), 'Actual raw evidence references mandatory'
    inventory=sealed(args.provider_inventory,args.provider_inventory_sha256).decode(); bypath={}
    for z in csv.DictReader(inventory.splitlines(),delimiter='\t'):
        p=(W/z['object_relative']).resolve()
        if not p.is_relative_to(W) or p in bypath:raise ValueError('Unsafe or duplicate provider path')
        bypath[p]={'relative':z['object_relative'],'sha256':z['sha256'],'bytes':int(z['bytes'])}
    providers={n['provider'] for n in nodes.values()};pbytes={};pmeta={}
    for s in providers:
        p=Path(s).resolve();v=bypath[p];b=sealed(p,v['sha256']);assert len(b)==v['bytes'];pbytes[s]=len(b);pmeta[s]=v
    result=partition(nodes,gens,adj,roots,pbytes,args.max_names,args.max_provider_bytes,args.max_stages)
    out=args.output;out.mkdir(parents=True,exist_ok=False)
    plans=[]
    for r in result:
        i=r['stage'];d=out/f'stage-{i:03}';d.mkdir()
        m={k:v for k,v in r.items() if k not in ('selected','generated','providers')}
        m['selected_count']=len(r['selected']);m['generated_count']=len(r['generated']);m['provider_count']=len(r['providers']);m['prior_stage_numbers']=list(range(1,i))
        m['status']='SOURCE ONLY graph partition; actual selected import preflight and strict/K/type/own-name/raw checks required'
        for n,src in [('roots.txt','roots'),('expected-new.txt','selected'),('generated-extras.txt','generated'),('providers.absolute.txt','providers')]:
            (d/n).write_text(''.join(x+'\n' for x in r[src]))
        (d/'providers.relative.sha256').write_text(''.join(f"{pmeta[p]['sha256']}  {pmeta[p]['relative']}\n" for p in r['providers']))
        (d/'stage-plan.json').write_text(json.dumps(m,indent=2,sort_keys=True)+'\n')
        (d/'STAGE-SOURCE.sha256').write_text(''.join(f'{sha(p.read_bytes())}  {p.name}\n' for p in sorted(d.iterdir())))
        plans.append(m)
    summary={'status':'SOURCE ONLY; actual raw data precondition only, no Lean/proof replay/claim', 'graph_sha256':args.graph_sha256,'inventory_sha256':args.provider_inventory_sha256,'roots_sha256':args.roots_sha256,'terminal_identity_report_sha256':args.terminal_identity_report_sha256,'selected_count':len(nodes),'generated_count':len(gens),'stage_count':len(plans),'max_names':args.max_names,'max_provider_bytes':args.max_provider_bytes,'plans':plans}
    (out/'PLAN.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    files=[p for p in sorted(out.rglob('*')) if p.is_file()];(out/'SOURCE.sha256').write_text(''.join(f'{sha(p.read_bytes())}  {p.relative_to(out)}\n' for p in files))
    print(json.dumps({k:summary[k] for k in ['status','selected_count','generated_count','stage_count','max_names','max_provider_bytes']},indent=2))
if __name__=='__main__':main()
