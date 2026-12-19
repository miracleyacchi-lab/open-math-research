"""Both masks get the same certified prefix-table implementation."""
import pathlib, re, sys
p=pathlib.Path(sys.argv[1]); blocs=int(sys.argv[2]); kinds=sys.argv[3:]
for kind in kinds:
 root='CenteredFull'+kind
 q=p/(root+'Bench.lean')
 s=q.read_text()
 def get(n):
    expr=re.search(r'def '+n+r' \(i : Fin 25\)[^\n]*?#\[([^\]]*)\]',s)[1]
    return list(map(int,expr.split(', ')))
 masks, tails=get('literalMask'),get('literalTail')
 m=[(i+1)*1182//25-i*1182//25 for i in range(25)]
 d=[m[i]+m[(i+1)%25]-77 for i in range(25)]
 def prefixes(donor,side):
    runs=[]
    for lo in [0,m[donor]-tails[donor]]:
       arr=[0]
       for i in range(d[donor]):
           val=(masks[donor]>>(lo+i))&1
           arr.append(arr[-1]+int(val==side))
       runs.append(arr)
    return runs
 ns='namespace RectangularH3.Centered.Full'+kind+'Audit'
 order=[]
 for start in range(0,25,blocs):
    one=[f'import {root}Base','import CenteredPrefixTableAudit',ns,'open Histogram','set_option maxRecDepth 16000','set_option maxHeartbeats 8000000']
    module=root+f'Fast{start:02}';order.append(module)
    for j in range(start,min(25,start+blocs)):
        tag=f'{j:02}'
        one+=['section',f'private def g{tag} : Fin 25 := ⟨{j},by decide⟩']
        for side,lab,sub in [(0,'w','pri'),(1,'z','sec')]:
            for l,arr in enumerate(prefixes((j-2-side)%25,side)):
                position='u' if l==0 else f'((size (g{sub} g{tag})-literalTail (g{sub} g{tag}))+u)'
                one += [f'private def {lab}{l}_{tag} (u : Nat) := (#{arr} : Array Nat)[u]!',
                    f'private theorem {lab}{l}_{tag}ok : PrefixAudit.prefixTableCheck (fun u => paint (g{sub} g{tag}) {position} == g{tag}.val) (diff (g{sub} g{tag})) {lab}{l}_{tag} = true := by decide +kernel']
            one+=[f'private def {lab}F{tag} (v : Fin (size (g{sub} g{tag}))) : Nat :=',
              f'  PrefixAudit.tableWeight (paint (g{sub} g{tag})) (size (g{sub} g{tag})-literalTail (g{sub} g{tag}))',
              f'    (diff (g{sub} g{tag})) g{tag}.val v.val {lab}0_{tag} {lab}1_{tag}',
              f'private theorem {lab}eq{tag} : {lab} g{tag} = {lab}F{tag} := by',
              '  funext i',
              '  exact PrefixAudit.rawWeight_eq_tableWeight _ _ _ _ _ _ _',
              f'    (by decide +kernel) {lab}0_{tag}ok {lab}1_{tag}ok']
        one += [f'private theorem cap{tag} : overlapReceiptCheck (wF{tag}) (zF{tag})',
            f'    (permAt pa g{tag}) (permAt pi g{tag}) (permAt qa g{tag}) (permAt qi g{tag}) (slots g{tag}) (cap g{tag}) = true := by decide +kernel',
            f'theorem ok{tag} : rowPass g{tag} = true := by',
            f'  unfold rowPass; rw [weq{tag}, zeq{tag}]; exact cap{tag}',
            f'private theorem df{tag} : slots g{tag} * cap g{tag} - (1182-size g{tag}-size (gpre g{tag})) ≤',
            f'    (List.ofFn (fun v => wF{tag} v - 1)).sum + (List.ofFn (fun v => zF{tag} v - 1)).sum := by decide +kernel',
            f'theorem demand{tag} : demand g{tag} := by',
            f'  unfold demand; rw [weq{tag}, zeq{tag}]; exact df{tag}',
            'end']
    # local names are unique across files; same statements as slow relay
    one+=['#print axioms ok'+f'{start:02}',f'end RectangularH3.Centered.Full{kind}Audit']
    p.joinpath(module+'.lean').write_text('\n'.join(one)+'\n')
 final=p.joinpath(root+'Final.lean').read_text()
 final=final[final.index('namespace'):]
 p.joinpath(root+'FastFinal.lean').write_text(''.join(f'import {name}\n' for name in order)+final)
 print(root+'Base '+' '.join(order)+' '+root+'FastFinal')
