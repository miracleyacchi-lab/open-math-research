"""Construct pending exact Lean batches, omitting the already proved nine,
matching and pencil/spare cases. Each actual layout is checked in Lean."""
import collections, json, pathlib, sys
w=pathlib.Path(sys.argv[1]); existing={(a,b) for a,b,*_ in json.loads((w/'wing-g9-accepted-input.json').read_text())}
R=collections.defaultdict(list)
def gate(a,b,c,r):
    s=min(a,r//(c//2)); return c%2==0 and s>=3 and 2*a*b<=2*r+s*(a+b-2)
for f in sorted(w.glob("wing-pure*-2305.jsonl")):
    for line in f.read_text().splitlines():
        a,b,r,z=json.loads(line); c=a+b+1; D=a+b+c-2
        if (a,b) in existing or a*b%D<=2 or a*b%D+1==D: continue
        if any(gate(*p,r) for p in ((a,b,c),(a,c,b),(b,c,a))): continue
        if b*c<=r+r//a*(b+c-2) or a*c<=r+r//b*(a+c-2): continue
        existing.add((a,b)); R[a].append((b,c,r,z))
queue=[]
for a, records in sorted(R.items()):
    records.sort()
    import_modules=[]
    for k in range(0,len(records),3):
        m=f'ThirdWingThinA{a}Part{k//3:02d}'
        import_modules.append(m); queue.append(m)
        out=['import ThirdGridReceiptBridgeNext','import Mathlib.Tactic.FinCases','namespace RectangularH3.EarlyTransport46',
             'set_option maxRecDepth 24000','set_option maxHeartbeats 32000000']
        for b,c,r,z in records[k:k+3]:
            n=f'wing_thin_{a}_{b}'
            rows=", ".join("("+",".join(str(v) for v in row)+")" for row in z)
            out += [f'private def {n}_arr : List (ℕ × ℕ × ℕ) := [{rows}]',
                    f'private theorem {n}_receipt : allocReceiptNext {a} {b} {r} {n}_arr := by',
                    '  unfold allocReceiptNext','  refine ⟨by decide +kernel, ?_, ?_⟩',
                    '  · intro i','    fin_cases i <;> decide +kernel',
                    '  · intro g','    fin_cases g <;> decide +kernel',
                    f'theorem {n}_actual : GridSpan {a} {b} {c} (expected {a} {b} {c}) :=',
                    f'  grid_of_allocReceipt_next (by decide) {n}_receipt',
                    f'#print axioms {n}_actual']
        out.append('end RectangularH3.EarlyTransport46')
        (w/'src'/f'{m}.lean').write_text('\n'.join(out)+'\n')
    series=[p[0] for p in records]
    if series==list(range(series[0],series[-1]+1)):
        m=f'ThirdWingThinA{a}Interval'; queue.append(m)
        out=[f'import {n}' for n in import_modules]+['import Mathlib.Tactic.IntervalCases','namespace RectangularH3.EarlyTransport46',
          f'theorem wing_thin_{a}_interval {{b : ℕ}} (hl : {series[0]}≤b) (hu : b≤{series[-1]}) :',
          f'    GridSpan {a} b ({a}+b+1) (expected {a} b ({a}+b+1)) := by',
          '  interval_cases b']
        out += [f'  · exact wing_thin_{a}_{b}_actual' for b in series]
        out += [f'#print axioms wing_thin_{a}_interval','end RectangularH3.EarlyTransport46']
        (w/'src'/f'{m}.lean').write_text('\n'.join(out)+'\n')
(w/'wing-thin-verified-order-next').write_text('\n'.join(queue)+'\n')
(w/'wing-thin-2329-index.json').write_text(json.dumps({a:[z[0] for z in r] for a,r in sorted(R.items())},indent=1)+'\n')
print(len(queue),sum(map(len,R.values())))
