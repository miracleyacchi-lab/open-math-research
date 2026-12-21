from pathlib import Path
import sys
import re,json
D=Path(__file__).resolve().parent
core=Path(sys.argv[1]) if len(sys.argv)>1 else Path('h3-publish-1139/Verified/D8Pair/BandD8WidePairCore1139.lean')
words=[int(t,16) for t in re.findall(r'0x[0-9a-f]+',core.read_text())]
assert len(words)==494
trace=Path(sys.argv[2]) if len(sys.argv)>2 else Path('/tmp/h3-d8-actual-1139/terminal-factors.json')
a=json.loads(trace.read_text())
ns='RectangularH3.LowDeficit.BAND.D8Terminal'
Opts='set_option maxRecDepth 30000\nset_option maxHeartbeats 3000000'
for i in range(1,11):
    W=f'D8TerminalLocalWords{i}'
    C=f'D8TerminalLocalCheck{i}'
    A=f'D8TerminalLocalArm{i}'
    spt=lambda s:(i,s)
    ww=[words[38*i+s] for s in range(38)]; ls=a['Y436']; rs=a['C'][i]
    dd=[sum(t*((w>>(32*k))&1023) for t,w in zip(ls,ww)) for k in range(57)]
    assert [x%1009 for x in dd]==rs
    cs=[x//1009 for x in dd]
    S=(D/'D8TerminalLocalCheck0.lean').read_text()
    for name,data in [('lit',ww),('l',ls),('r',rs),('q',cs)]:
        if name=='lit': continue
        S=re.sub(rf'(def {name}0 [^\n]+:= \(#\[)[^\]]+',lambda m:m[1]+','.join(map(str,data)),S)
    S=S.replace('import D8TerminalLocalWords0','import BandWidePairWords1139')
    S=S.replace(f'namespace {ns}',f'namespace {ns}\ndef lit0 (s : Fin 38) : Nat := (#[\n  '+',\n  '.join(map(hex,ww))+'\n] : Array Nat)[s.val]!')
    S=S.replace(' D8WidePair1139','').replace('Fin 13','Fin 38')
    for name in ['lit','l','r','q']:
        S=S.replace(name+'0',name+str(i))
    (D/f'{C}.lean').write_text(S)
    # No local contraction in the physical-table unfolding module.
    P=[f'import {C}','import BandD8WidePairCore1139',Opts,f'namespace {ns}','open D8WidePair1139']
    for j in range(38):
        P.append(f'private theorem link{i}_{j} : pairBasisWord ({i},{j}) = {hex(ww[j])} := rfl')
    P.append(f'theorem link{i} (s : Fin 38) : pairBasisWord ({i},s) = lit{i} s := by\n  fin_cases s')
    P.extend(f'  · exact link{i}_{s}' for s in range(38))
    P.append(f'#print axioms link{i}\nend {ns}')
    (D/f'{W}.lean').write_text('\n'.join(P)+'\n')
    S=(D/'D8TerminalLocalArm0.lean').read_text().replace('import D8TerminalLocalCheck0',f'import {W}')
    S=S.replace('Fin 13','Fin 38').replace('13*','38*').replace('(s,37)',f'({i},s)')
    S=S.replace('terminalArm0_local',f'terminalArm{i}_local').replace('readRow (0:J)',f'readRow ({i}:J)').replace('readRow 0',f'readRow {i}').replace('selectedArm 0',f'selectedArm {i}')
    S = re.sub(r'  have hidx :[^\n]*', f'  have hidx : (⟨(readRow ({i}:J)).val+1, by decide⟩ : Fin 13) = {i} := by decide', S)
    S=S.replace('dif_neg (by decide : ¬','dif_pos (by decide :').replace('x436','y436')
    for name in ['lit','l','r','q','link']: S=S.replace(name+'0',name+str(i))
    (D/f'{A}.lean').write_text(S)
