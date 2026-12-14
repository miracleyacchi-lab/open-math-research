"""Rebuild arithmetic pages in an isolated Lean directory or check their recorded hashes.
The left matrix is literal at this stage; this report is not a square H2 certificate.
"""
import argparse,csv,hashlib,json,os,pathlib,subprocess as sp,sys
P=pathlib.Path
here=P(__file__).resolve().parent
project=here.parent
records=project/'records/integration'
def sha(f):
    with f.open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def write(f,text):
    tmp=f.with_suffix(f.suffix+'.tmp')
    tmp.write_text(text)
    tmp.replace(f)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('work',type=P)
    ap.add_argument('--report',type=P,required=True)
    ap.add_argument('--check-existing',action='store_true')
    ap.add_argument('--partial',action='store_true')
    args=ap.parse_args()
    if not __debug__:raise RuntimeError('activate all assertions')
    work=args.work.resolve()
    work.mkdir(exist_ok=True,parents=True)
    with (here/'pending61.csv').open() as f:keys=[r['a']+'_'+r['m'] for r in csv.DictReader(f)]
    assert len(set(keys))==61
    script=here/'emit_rows.py'
    scripts=[script,here/'template_pivots.py',here/'verify_templates.py',here/'gram.py',
             here/'head_schur.py',here/'verify107.py',here/'sparse61.py',here/'pending61.csv',
             here/'templates61.json',here/'core61.json',records/'inverses61.json',project/'integration/NumericRows.lean']
    meta=json.loads((records/'checked.json').read_text())
    pages={}
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',LEAN_NUM_THREADS='1',LEAN_PATH=str(work))
    def run(*cmd,**kw):sp.run(list(cmd),cwd=work,env=env,check=True,**kw)
    for prefix,sel,kinds,limit in [('Units8',['8_33'],['block','border','core'],150000),
                   ('OtherBlocks',[k for k in keys if k!='8_33'],['block'],215000)]:
        run(sys.executable,'-B',script,work,'--case',*sel,'--kind',*kinds,'--prefix',prefix,'--limit',str(limit))
        pages.update(json.loads((work/(prefix+'.json')).read_text()))
    version=sp.check_output(['lean','--version'],env=env,cwd=work,text=True).strip()
    assert meta['toolchain'].split(':v')[-1] in version
    flags=meta['lean_flags']
    src=project/'integration/NumericRows.lean'
    if args.check_existing:
        base=meta['modules']['NumericRows']
        assert base['leanchecker'] and base['source_sha256']==sha(src)
        assert base['olean_sha256']==sha(work/'NumericRows.olean')
    else:
        if (work/'NumericRows.olean').is_symlink():raise ValueError('use a clean work directory')
        guard=work/'NumericRows.guard'
        def key():
            return [version,flags,sha(src),sha(work/'NumericRows.olean')]
        if not (guard.exists() and (work/'NumericRows.olean').exists() and json.loads(guard.read_text())==key()):
            write(work/'NumericRows.lean',src.read_text())
            with (work/'NumericRows.log').open('w') as log:
                run('lean',*flags,'-o','NumericRows.olean','NumericRows.lean',stdout=log,stderr=sp.STDOUT)
            run(sys.executable,'-B',project/'audit.py','NumericRows.lean','NumericRows.log')
            run('leanchecker','NumericRows')
            write(guard,json.dumps(key()))
    report={'scope':'literal numeric products; no identification of the original minors',
       'lean':version,'flags':flags,'inputs':{f.name:sha(f) for f in scripts},
       'numeric_object':sha(work/'NumericRows.olean'),'pages':{}}
    all_units=set()
    for name,info in pages.items():
        source,obj,log,kernel,ok,guard=[work/(name+'.'+ext) for ext in
                                     ['lean','olean','log','kernel','ok','guard']]
        assert sha(source)==info['source_sha256']
        key=[version,flags,sha(source),report['numeric_object']]
        def checksum():
            return ''.join(sha(f)+'  '+f.name+'\n' for f in (source,obj,log))
        done=ok.exists() and obj.exists() and log.exists() and kernel.exists() and checksum()==ok.read_text()
        if args.check_existing:
            if not done and args.partial and not ok.exists():continue
            if not done:raise ValueError(name+' missing or hash mismatch')
        elif not (done and guard.exists() and json.loads(guard.read_text())==key):
            if ok.exists():ok.unlink()
            with log.open('w') as out:run('lean',*flags,'-o',obj.name,source.name,stdout=out,stderr=sp.STDOUT)
            with kernel.open('w') as out:run('leanchecker',name,stdout=out,stderr=sp.STDOUT)
            write(guard,json.dumps(key))
            write(ok,checksum())
        run(sys.executable,'-B',project/'audit.py',source,log,stdout=sp.DEVNULL)
        assert len(info['units'])==source.read_text().count('#print axioms ')
        for key,part,_,_,_ in info['units']:
            assert (key,part) not in all_units
            all_units.add((key,part))
        report['pages'][name]=dict(source=sha(source),olean=sha(obj),axioms=sha(log),
                                   product_manifest=sha(work/('Units8.json' if name.startswith('Units') else 'OtherBlocks.json')),
                                   count=len(info['units']),leanchecker=True)
    report['blocks']=sum(p.startswith('d') for k,p in all_units)
    report['borders']=sum(p.startswith('b') for k,p in all_units)
    report['cores']=sum(p=='last' for k,p in all_units)
    report['complete_for_selected_products']=len(report['pages'])==len(pages)
    if not args.partial:
        assert {k for k,p in all_units}==set(keys)
        assert [report[t] for t in ('blocks','borders','cores')]==[851,2,1]
    write(args.report,json.dumps(report,indent=2)+'\n')
    print('Matched',len(report['pages']),'pages of',len(pages),'and',len(all_units),'numerical tests')
if __name__=='__main__':main()
