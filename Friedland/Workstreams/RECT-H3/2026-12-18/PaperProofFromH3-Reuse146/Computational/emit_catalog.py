from pathlib import Path
import json
rows=json.loads(Path('additional.json').read_text())
parts=[('uniform',[(a,b,c,r//a) for a,b,c,r in rows if r%a==0],48,'uniformAccept146 q'),
       ('uneven',[(a,b,c,r) for a,b,c,r in rows if r%a],8,'unevenAccept146 q.1 q.2.1 q.2.2.1 q.2.2.2')]
code=[]
for typ,values,cut,accept in parts:
    names=[]; passes=[]
    for k in range(0,len(values),cut):
        name=f'{typ}Chunk146_{k//cut}'
        names.append(name); passes.append(name+'_pass')
        code.append(f'def {name} : List OverlayFormat146 := [\n '+',\n '.join(map(str,values[k:k+cut]))+'\n]')
        code.append(f'set_option maxRecDepth 6000 in\nset_option maxHeartbeats 1200000 in\ntheorem {name}_pass : {name}.all (fun q => decide ({accept})) = true := by decide +kernel')
    code.append(f"def {typ}Chunks146 : List (List OverlayFormat146) := [{', '.join(names)}]")
    code.append(f"theorem {typ}Chunks146_pass : {typ}Chunks146.all (fun xs => xs.all (fun q => decide ({accept}))) = true := by\n  simp [{typ}Chunks146, {', '.join(passes)}]")
    print(typ,len(values),len(names))
Path('CenteredOverlayCatalog146.lean').write_text(Path('catalog_template.lean').read_text().replace('__GENERATED__','\n\n'.join(code)))
