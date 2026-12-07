"""Extract only the finite proof dependencies from diagnostic discovery."""
import json,pathlib,hashlib
D=pathlib.Path(__file__).resolve().parent
J=json.loads((D/'discovery.json').read_text())
I=json.loads((D/'fermat_inputs.json').read_text())
lookup={str(int(row['k'])*2**row['n']+1):row for row in I['rows']}
certs=J['prime_certificates']; needed=set(); cases=[]

def prime_dep(ps):
    ps=str(ps)
    if ps in needed:return
    needed.add(ps)
    for qs,v,w in certs[ps].get('rows',[]):prime_dep(qs)

for entry in J['results']:
    a=entry['all_E']; t=a['terminal']
    if t is None:continue
    assert not a['seeds']
    roots=set(a['roots']);parent={q:p for p,q in a['edges']}
    vertices=set(); wanted_edges=set()
    def visit(ps):
        if ps in vertices:return
        vertices.add(ps)
        if ps in roots:return
        p=parent[ps];wanted_edges.add((p,ps));visit(p)
    visit(t['parent'])
    if t['type']=='collision':
        kind,*arg=t['previous']
        if kind=='row':visit(arg[0])
        elif kind=='source2':visit(t['q'])
        else:raise ValueError(t)
    chosen_roots=sorted(roots&vertices,key=int)
    selected_edges=[edge for edge in a['edges'] if tuple(edge) in wanted_edges]
    item={'r':entry['r'],'roots':[{'p':p,'k':lookup[p]['k'],'v':lookup[p]['n']} for p in chosen_roots],
          'edges':selected_edges,'terminal':t}
    cases.append(item)
    for p in vertices:prime_dep(p)
    prime_dep(t['q'])

out={'schema':'erdos1052-forced-ordinary-collision-v1','assumptions':'Exact E; positive a,e; P finite distinct primes outside 2,5.',
     'cases':cases,'prime_certificates':{p:certs[p] for p in sorted(needed,key=int)}}
raw=json.dumps(out,indent=2)+'\n';(D/'certificates.json').write_text(raw)
summary={'status':'certificate extracted; independently verify before relying on it',
         'new_all_E_levels':[x['r'] for x in cases],
         'new_count':len(cases),'new_above_275':sum(x['r']>275 for x in cases),
         'previously_unresolved_now_closed':[x['r'] for x in cases if x['r']<=275],
         'unresolved_tested':[x['r'] for x in J['results'] if x['all_E']['terminal'] is None],
         'input_levels':sorted({x['r'] for x in I['rows']}),'input_rows':len(I['rows']),
         'roots':sum(len(x['roots']) for x in cases),'edges':sum(len(x['edges']) for x in cases),
         'prime_certificates':len(needed),'methods':{m:sum(certs[p]['method']==m for p in needed) for m in ['trial','proth','pocklington']},
         'terminal_types':{m:sum(x['terminal']['type']==m for x in cases) for m in ['square','collision']},
         'certificate_sha256':hashlib.sha256(raw.encode()).hexdigest(),'certificate_bytes':len(raw.encode())}
(D/'certificate_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
