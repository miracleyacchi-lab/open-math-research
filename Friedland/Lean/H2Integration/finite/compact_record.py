"""Bind compressed numeric checks to their exact input records, without re-elaboration."""
from pathlib import Path
from emit_rows import HERE,decode,units
from replay_rows import sha
from compact_units import render
from windows import split
import argparse,json,subprocess,sys

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path)
    p.add_argument('--case',required=True)
    p.add_argument('--window',type=int)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    k=args.case
    d=HERE.parent
    tags=[HERE/'templates61.json',HERE/'core61.json',d/'records/integration/inverses61.json',
          HERE/'emit_rows.py',HERE/'compact_units.py',d/'integration/NumericRows.lean',
          d/'integration/NumericSound.lean']
    if args.window:tags.extend([HERE/'windows.py',d/'integration/Window.lean'])
    data,cores,prior=(json.loads(f.read_bytes()) for f in tags[:3])
    assert prior['certificate_file']==sha(tags[0])
    report={'case':k,'window':args.window,'inputs':{f.name:sha(f) for f in tags},
            'scope':'numeric checks of border and final matrices, separate from their identification',
            'checks':{}}
    for part,A,X in units(decode(data[k]),decode(cores[k]),prior['results'][k],{'core','border'}):
        original='Unit'+k+'_'+part
        raw=render(original,A,X)
        name=original
        if args.window:
            name='Check'+original
            raw=split(raw,args.window).replace('Friedland.Word.Numeric.'+original,'Friedland.Word.Numeric.'+name)
        source,obj,log,ok,ker=(args.work/(name+'.'+ext) for ext in ('lean','olean','log','ok','kernel'))
        assert source.read_bytes()==raw.encode()
        assert ok.read_text()==''.join(sha(f)+'  '+f.name+'\n' for f in (source,obj,log))
        assert ker.is_file()
        subprocess.run([sys.executable,'-B',d/'audit.py',source,log],check=True)
        report['checks'][name]=dict(n=len(A),source=sha(source),olean=sha(obj),bytes=len(raw.encode()),
                                    axiom_log=sha(log),declarations=raw.count('#print axioms '),leanchecker=True)
    assert len(report['checks'])==len(prior['results'][k]['borders'])+1
    args.output.write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':main()
