import argparse, hashlib, importlib.util, json, math
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('evidence',type=Path);a=ap.parse_args()
file=a.evidence/'g29_25_47_75_light.json'
sp=importlib.util.spec_from_file_location('geometry',a.evidence/'g29_25_47_75.py')
geo=importlib.util.module_from_spec(sp);sp.loader.exec_module(geo)
j=json.loads(file.read_text()); blocks=[]
for key,v in j['blocks'].items():
 keys=tuple(map(int,key.split(','))); rs=geo.rows(keys)
 sizes=[(geo.a-geo.sizes[k])*(geo.b-geo.sizes[k]) for k in keys]
 selected=[rs[i] for i in v['cols']]
 counts=[sum(t[2]==(k,) for t in selected) for k in keys]
 shared=sum(len(t[2])>1 for t in selected); n=sum(sizes)
 assert len(selected)==n and sum(counts)+shared==n and v['source_seed']==1
 blocks.append(dict(block=key,sizes=sizes,ordinary=counts,coupling=shared,n=n,density_structural=sum(counts[i]*sizes[i] for i in range(len(keys)))+shared*n))
dims=[x['n'] for x in blocks];ordinary=[n for x in blocks for n in x['ordinary']]
model={
'evidence_sha256':hashlib.sha256(file.read_bytes()).hexdigest(),
'blocks':blocks,'nblocks':len(blocks),'dims_histogram':{n:dims.count(n) for n in sorted(set(dims))},'ordinary_histogram':{n:ordinary.count(n) for n in sorted(set(ordinary))},
'full_dense_entries':sum(n*n for n in dims),
'full_dense_inner_terms':sum(n**3 for n in dims),
'selected_structural_entries':sum(x['density_structural'] for x in blocks),
'ordinary_square_entries_model':sum(n*n for n in ordinary),
'ordinary_square_inner_terms_model':sum(n**3 for n in ordinary),
'ordinary_tiles_8x46_model':sum(math.ceil(n/8)*math.ceil(n/46) for n in ordinary),
'coupling_histogram':{n:sum(x['coupling']==n for x in blocks) for n in sorted(set(x['coupling'] for x in blocks))},
'block01':{'required_equalities':2*1103**2,'tiles_8x46':2*math.ceil(1103/8)*math.ceil(1103/46),
'triangular_residue_digits_two_banks':2*1103*1104,'packed_tapes_bytes_theoretical':math.ceil(2*1103*1104*10/8)},
}
print(json.dumps(model,ensure_ascii=False,indent=2))
