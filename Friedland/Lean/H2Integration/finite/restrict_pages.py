"""Generate independent short product pages using the exact scattered coordinates."""
from pathlib import Path
from restrict_blocks import HERE,sha,decode,assemble
import argparse,json,tempfile
def pages(keys,dest,limit):
    files=[HERE/'templates61.json',HERE/'core61.json',HERE.parent/'records/integration/inverses61.json']
    data,cores,prior=[json.loads(f.read_bytes()) for f in files]
    archived=json.loads((HERE.parent/'records/integration/restricted61.json').read_bytes())['cases']
    assert prior['certificate_file']==sha(files[0].read_bytes())
    dest.mkdir(parents=True,exist_ok=True)
    out={}
    for key in keys or data:
        with tempfile.TemporaryDirectory() as tmp:
            rec=assemble(key,decode(data[key]),decode(cores[key]),prior['results'][key],Path(tmp))
            specs=rec['sources'];rec['sources']=[]
            assert rec==archived[key]
            head='import RectRows\n'
            text=head;subset=[];idx=0
            def finish():
                name=f'Restrict_{key}_{idx}'
                path=dest/(name+'.lean')
                if path.exists() and path.read_text()!=text:
                    raise ValueError('Changed page. Choose another output directory.')
                path.write_text(text)
                out[name]=dict(case=key,source=sha(text.encode()),blocks=subset)
            for unit,digest in specs:
                payload=(Path(tmp)/(unit+'.lean')).read_bytes()
                assert sha(payload)==digest
                piece=payload.decode().removeprefix(head)
                if subset and len((text+piece).encode())>limit:
                    finish()
                    idx+=1;text=head;subset=[]
                text+=piece;subset.append(unit)
            if subset:finish()
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('dest',type=Path)
    p.add_argument('--case',nargs='+')
    p.add_argument('--limit',type=int,default=225000)
    p.add_argument('--manifest',default='Restrict.json')
    a=p.parse_args()
    result=pages(a.case,a.dest,a.limit)
    (a.dest/a.manifest).write_text(json.dumps(result,indent=1)+'\n')
    print(len(result),'pages',sum(len(x['blocks']) for x in result.values()),'blocks')
