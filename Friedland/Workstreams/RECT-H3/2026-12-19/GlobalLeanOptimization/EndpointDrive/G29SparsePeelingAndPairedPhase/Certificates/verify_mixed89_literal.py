import argparse, hashlib, json, pathlib
args = argparse.ArgumentParser()
args.add_argument("recipe", type=pathlib.Path)
args.add_argument("certificate", type=pathlib.Path)
a = args.parse_args()
p=a.recipe
assert hashlib.sha256(p.read_bytes()).hexdigest() == '0d2a57c355857948092912e663b6505d401e29e33d477c22de419f273cc29733'
orig=json.loads(p.read_text())
data=json.loads(a.certificate.read_text())
def key(r): return (r[0],r[1],tuple(r[2]))
exact=orig['blocks']['8,9']['reduced_recipe']
byrow={key(r): i for i,r in enumerate(exact)}
assert len(byrow)==1402
sel = [byrow[key(r)] for r in data['rows']]
assert len(set(sel))==1387
for ax, lo, hi, width in [(8,8,14,6),(9,14,23,9)]:
    off=0 if ax==8 else 6
    for k,j in enumerate(range(lo,hi)):
        assert data['x'][j]==data['y'][j]==[off+k]
actual={}
for r,(u,v,aa) in enumerate(data['rows']):
    for k in aa:
        q = 6 if k==8 else 0
        for x in data['x'][u]:
            for y in data['y'][v]:
                if k==8:
                    if x>=q and y>=q: actual[r,(x-q)*41+y-q]=1
                elif not (6<=x<15 or 6<=y<15):
                    actual[r,779+(x-(9 if x>=15 else 0))*38+y-(9 if y>=15 else 0)]=1
peel=data['peel']
edges={tuple(p[:2]):p[2] for p in data['off']}
assert len(edges)==251 and len(actual)==1638
assert {(peel[i][1],peel[j][2]):v for (i,j),v in edges.items()}|{(r,c):z for _,r,c,z in peel}==actual
assert data['selector']==sel
assert all(z in {-1, 1} for _,_,_,z in peel)
assert len({r for _,r,_,_ in peel})==len({c for _,_,c,_ in peel})==1387
assert all(peel[min(i,j)][0]==('C' if i<j else 'R') for i,j in edges)
print('literal selector injective, 1387/1402; axes are own=6+9 basis vectors; independent literal tensor-product reconstruction matched 1638 entries')
print('diagonal values',set(p[3] for p in peel), 'unselected indices', sorted(set(range(1402))-set(sel)))
