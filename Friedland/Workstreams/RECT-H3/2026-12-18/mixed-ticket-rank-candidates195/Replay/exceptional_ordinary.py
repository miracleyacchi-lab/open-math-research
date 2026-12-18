#!/usr/bin/env python3
"""Build ordinary seats of each mixed receiver and a typed handoff for
only its concrete overlapping seats. No numerical rank computation."""
import argparse,json,subprocess,sys,tempfile
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('repo',type=Path)
parser.add_argument('out',type=Path,help='existing output of exceptional_third.py')
parser.add_argument('--coverage-dir',type=Path,default=Path('/tmp/h3-w189-coverage'))
parser.add_argument('--bank-dir',type=Path,default=Path('/tmp/h3-w189-bank'))
x=parser.parse_args()
cov,bank=x.coverage_dir,x.bank_dir
sys.path.insert(0,str(cov))
from paired_roster_catalog155 import read_pin,receipts
from batch_inputs import split_receipt
from audit import load_audit_banks

pinned,cases,library=read_pin(x.repo)
code=load_audit_banks(cov/'audit_banks.py')
audit=json.loads((x.out/'SCOPE.json').read_text())
count=0
def save(path,source):
    if not path.is_file() or path.read_text()!=source: path.write_text(source)

def run(script,*params):
    return subprocess.check_output([sys.executable,str(script),*map(str,params)],text=True)
for a,b,c,r in sorted({tuple(q['format']) for q in audit}):
    T=receipts(pinned,a,b,c-(a+b-2),library)
    fmt=f'A{a}B{b}C{c}'; d=x.out/fmt; prefix='PairedInput'+fmt
    ns='RectangularH3.SmallWide.Paired186.Input'+fmt
    inp=json.loads((d/'THIRD-INPUT.json').read_text())
    m,start=inp['owner_counts'],inp['start']
    owner={start[i]+j:i for i in range(a) for j in range(m[i])}
    context=dict(D=T,a=a,b=b,r=r,M=m,A=start,owner=owner)
    exec(code,context)
    make=context['make']

    source=[]
    for rec in inp['receivers']:
        g=rec['receiver']
        q=next(q for q in audit if q['format']==[a,b,c,r] and q['receiver']==g)
        bad=q['two_ticket_seats']; cols=rec['columns']; width=rec['width']; N=len(cols)
        keep=[i for i in range(N) if i not in bad]
        n=len(keep)
        compact=[cols[i] for i in keep]
        src=T['receivers'][g]
        slots=[src['slots'][i] for i in keep]
        only=dict(T,receivers=[dict(s) for s in T['receivers']])
        only['receivers'][g]['slots']=slots
        banks=[]
        for j,S in enumerate(slots):
            for t in S['tickets']:
                if t['combination'] is not None:
                    o,e=t['owner'],t['eval']
                    banks.append(dict(slot=j,donor=o,tailIndex=e-start[o]-T['data'][o][0],**make(g,S,t)))
        z=split_receipt(only,banks,g)
        z.pop('shapes')
        data=dict(inp,receivers=[dict(z,receiver=g,columns=compact)])
        bn=f'Pilot{fmt}R{g}Bank'
        mn=f'PairedCatalogInput{fmt}MiddleR{g}'
        tn=f'PairedExceptionalOrdinary{fmt}TagsR{g}'
        rn=f'PairedExceptionalClose{fmt}R{g}'
        bns=f'Pilot{a}_{b}_{c}_R{g}'
        with tempfile.TemporaryDirectory() as tmp:
            tmp=Path(tmp); payload=tmp/'one.json'
            payload.write_text(json.dumps(data,separators=(',',':'))+'\n')
            save(d/(bn+'.lean'),run(bank/'emit_bank_lean.py',payload))
            middle_template=(cov/'PairedCatalogPilotMiddle190.lean').read_text()
            middle_template=middle_template.replace('(thirdData.labels s)','(orderedThird s)').replace('thirdLabels','orderedThird')
            tpl=tmp/'middle.lean';tpl.write_text(middle_template)
            middle=run(cov/'gen_middle.py',payload,tpl,'--receiver',g)
        insert=f"""
def ordSeat (s : Fin {n}) : Fin {N} :=
  (#[{','.join(map(str,keep))}] : Array (Fin {N}))[s.val]!

def orderedThird (s : Fin {n}) : List ℕ := thirdLabels (ordSeat s)
def orderedRaw (s : Fin {n}) : List (Option ℕ) := rawLabels (ordSeat s)

"""
        middle=middle.replace('def unitSeat',insert+'def unitSeat',1)
        assert '(orderedThird s)' in middle
        save(d/(mn+'.lean'),middle)
        tags=(bank/'PairedCatalogPilotTags191.lean').read_text().split('theorem tagAgreeR0',1)[0]
        tags=tags.replace('import PairedCatalogPilotMiddle190','IMPORTMIDDLE').replace(
            'import PairedInputA17B76C147RawR0','IMPORTRAW')
        tags=tags.replace('InputA17B76C147',f'Input{fmt}').replace('Pilot17_76_147_R0',bns)
        import re
        nums={33:len(z['unit_slots']),21:len(z['bank_specs']),54:n,30:width}
        tags=re.sub(r'\b(33|21|54|30)\b',lambda m:str(nums[int(m[0])]),tags)
        # Scope the template replacement to the variable receiver token,
        # without changing numeric tokens in the already substituted names.
        tags=tags.replace('.R0','.R'+str(g)).replace('BlockR0','BlockR'+str(g)).replace(
            'BankR0','BankR'+str(g)).replace('middleR0','middleR'+str(g))
        tags=tags.replace('IMPORTMIDDLE','import '+mn).replace('IMPORTRAW','import '+prefix+f'RawR{g}')
        tags=tags.replace('rawLabels','orderedRaw')
        tags+=f"""theorem tagAgreeR{g} (s : Fin {n}) (j : Fin {width}) :
    R{g}.rawTag (ordSeat s) j = middleR{g}.tag s j := by
  have eq := rawBands.tag_eq_of_readback {g} rawLabels thirdLabels (by decide) rawChecks thirdLength
  -- Compare option tags at one explicit original slot, with exact Fin values.
  apply Option.map_injective (fun _ _ hv => Fin.ext hv)
  rw [middleTagValue]
  exact rawBands.tag_val {g} rawLabels thirdLabels (by decide) rawChecks thirdLength (ordSeat s) j

#print axioms tagAgreeR{g}
end
end {ns}.R{g}
"""
        # tag_eq_of_readback is global; its underlying value lemma suffices
        # using the one certified slot, see the common helper.
        tags=tags.replace('  have eq := rawBands.tag_eq_of_readback '+str(g)+' rawLabels thirdLabels (by decide) rawChecks thirdLength\n','')
        tags=tags.replace('exact rawBands.tag_val','exact rawBands.tag_value')
        save(d/(tn+'.lean'),tags)
        labels=f'PhysicalMiddleSeat (c:={c}) roster next (withSplitAddress roster coreWidth tailWidth ink) frameR{g} ({g} : Fin {a})'
        close=f"""import {tn}
import PairedOrdinaryPhysical194

namespace {ns}.R{g}
open Matrix RectangularH3.Packet RectangularH3.SmallWide.Paired186 RectangularH3.SmallWide.Paired187
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split186
noncomputable section

def ordinaryPhysical (s : Fin {n}) : {labels} (mark (ordSeat s)) := by
  refine catalog_physical_seat194 middleR{g} s (mark (ordSeat s)) start label_readback maskR{g} ?_ ?_
  · intro j i hi k hk
    have hh := mask_forward_eval s i hi k
    rw [← hk, Equiv.apply_symm_apply] at hh
    exact (mark_readback (ordSeat s) j).trans hh
  · intro y z hy j l ht
    exact raw_origin frameR{g} y z hy (ordSeat s) j ((tagAgreeR{g} s j).trans ht)

structure OverlapSeats where
"""+''.join(f'  seat{i} : {labels} (mark {i})\n' for i in bad)+f"""

theorem receiver_of_overlap (x : OverlapSeats) :
    Nonempty (PairedReceiptCertificate (b:={b}) (c:={c}) roster next
      (withSplitAddress roster coreWidth tailWidth ink) ({g} : Fin {a})) := by
  refine paired_certificate_of_physical_seats roster next (withSplitAddress roster coreWidth tailWidth ink)
    frameR{g} ({g} : Fin {a}) noFixed (finSumFinEquiv.trans (finCongr (by decide +kernel)))
    mark (thirdData.slot (by decide)) (fun o => massOverlap o (next o))
    (thirdData.mark_exterior thirdChecks roster label_readback) (thirdData.mark_fits thirdChecks (by decide)) ?_
  intro s
  apply Classical.choice
  fin_cases s
"""+''.join(f'  · exact ⟨'+(f'x.seat{i}' if i in bad else f'ordinaryPhysical {keep.index(i)}')+'⟩\n' for i in range(N))+f"""
#print axioms receiver_of_overlap
end
end {ns}.R{g}
"""
        save(d/(rn+'.lean'),close)
        source.append(rn)
        count+=n
    gname='PairedCatalogGrid'+fmt+'FromExceptional'
    # Preserve the previous grid closure interface by deriving its exact
    # receiver hypotheses from 1 or more overlapping seat obligations.
    field=lambda q:f"  r{q['receiver']} : R{q['receiver']}.OverlapSeats"
    val=lambda q:f"  r{q['receiver']} := R{q['receiver']}.receiver_of_overlap x.r{q['receiver']}"
    (d/f'PairedOverlapGrid{fmt}.lean').write_text(''.join(f'import {mod}\n' for mod in [gname,*source])+f"""
namespace {ns}
open RectangularH3.EarlyTransport46
structure ExactOverlapSeats where
"""+'\n'.join(map(field,inp['receivers']))+f"""

theorem grid_of_overlap (x : ExactOverlapSeats) : GridSpan {a} {b} {c} (expected {a} {b} {c}) :=
  pilot{a}{b}{c}_grid_of_exceptional {{
"""+'\n'.join(map(val,inp['receivers']))+'''
  }

#print axioms grid_of_overlap
end
''')
assert count==962
print(f'Built ordinary middleware for {count} seats and 20 receiver closures')
