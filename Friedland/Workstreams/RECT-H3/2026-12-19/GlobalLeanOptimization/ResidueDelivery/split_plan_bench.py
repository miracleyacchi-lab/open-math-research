"""Bound single-module memory; keep the same proof workload in both modes."""
import pathlib,sys
p=pathlib.Path(sys.argv[1])
block=int(sys.argv[2])
for kind in ['Old','Stride']:
    ns='namespace RectangularH3.Centered.Full'+kind+'Audit'
    top='CenteredFull'+kind
    s=p.joinpath(top+'Bench.lean').read_text()
    parts=s.split(ns)
    assert len(parts)==5
    # first namespace holds base definitions; second has chart guards.
    p.joinpath(top+'Base.lean').write_text(parts[0]+ns+parts[1]+ns+parts[2])
    cuts=parts[3].splitlines()[1:51]
    assert len(cuts)==50
    names=[]
    for j in range(0,25,block):
        name=top+f'Chunk{j:02}'; names.append(name)
        p.joinpath(name+'.lean').write_text('import '+top+'Base\n'+ns+'\nset_option maxRecDepth 16000\nset_option maxHeartbeats 8000000\n'+'\n'.join(cuts[2*j:2*min(25,j+block)])+'\nend RectangularH3.Centered.Full'+kind+'Audit\n')
    p.joinpath(top+'Final.lean').write_text(''.join('import '+n+'\n' for n in names)+ns+parts[4])
    print(top+'Base '+' '.join(names)+' '+top+'Final')
