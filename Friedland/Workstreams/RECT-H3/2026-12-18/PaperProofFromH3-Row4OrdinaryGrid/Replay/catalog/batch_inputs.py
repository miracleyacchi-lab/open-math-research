"""Receiver-independent extraction of exact interior/ordinary certificate inputs."""
from collections import Counter

def split_receipt(df,ledger,g):
    receiver=df['receivers'][g]
    assert receiver['g']==g
    slots=receiver['slots']; width=receiver['K']
    before=sum(df['owner_counts'][:g]); after=before+df['owner_counts'][g]
    bs=sorted((x for x in ledger if x['g']==g),key=lambda x:x['slot'])
    B=[p['slot'] for p in bs]
    unit_slots=[]; unit_labels=[]; decode=[]
    for i,s in enumerate(slots):
        n=[j for j in s['tickets'] if j['combination']]
        if not n:
            labels=s['completion']+[a for j in s['tickets'] for a in [j['eval'],*j['pure']]]
            assert len(labels)==len(set(labels))==width
            assert all(0<=a<df['rank'] and (a<before or after<=a) for a in labels)
            decode.append(f".inl {len(unit_slots)}")
            unit_slots.append(i); unit_labels.append(labels)
        else:
            assert len(n)==1 and i in B
            decode.append(f".inr {B.index(i)}")
    assert sorted([*unit_slots,*B])==list(range(len(slots)))
    return dict(bank_specs=bs,bank_slots=B,unit_slots=unit_slots,
                unit_labels=unit_labels,decode=decode,width=width,
                shapes=Counter((x['m'],x['s'],x['t'],x['d'],x['w']) for x in bs))

def lean_data(df,ledger,g):
    """Render just the numeric Lean table section for the chosen receiver.

    No frame assumptions or rank proof are attached here. The caller
    appends a matching generic proof-template instantiation. The output
    names follow the same recipe as the verified receiver-zero section.
    """
    Z=split_receipt(df,ledger,g)
    U,L,dec,B,bs=(Z[k] for k in ('unit_slots','unit_labels','decode','bank_slots','bank_specs'))
    nu,nb,ns=len(U),len(B),len(dec)
    def li(a): return '['+','.join(map(str,a))+']'
    def arr(a): return '#'+li(a)
    def numbered(name,size,typ,data,fallback="default"):
        return f"def {name} (i : Fin {size}) : {typ} :=\n  match i.val with\n"+''.join(
            f"  | {j} => {q}\n" for j,q in enumerate(data))+f"  | _ => {fallback}\n\n"
    src=f'''def midUnitSlots{g} (i : Fin {nu}) : Fin {ns} := ({arr(U)} : Array (Fin {ns}))[i.val]!
def bankSlots{g} (i : Fin {nb}) : Fin {ns} := ({arr(B)} : Array (Fin {ns}))[i.val]!
def decodeMiddle{g} (i : Fin {ns}) : Fin {nu} ⊕ Fin {nb} :=
  ({arr(dec)} : Array (Fin {nu} ⊕ Fin {nb}))[i.val]!

theorem middle{g}_slot_readback (i : Fin {ns}) :
    Sum.elim midUnitSlots{g} bankSlots{g} (decodeMiddle{g} i)=i := by
  fin_cases i <;> decide +kernel

'''
    src+=numbered(f'unit{g}MiddleLabels',nu,'List ℕ',[li(x) for x in L])
    src+=numbered(f'bank{g}',nb,'BankSpec',[
       '⟨'+','.join([*(str(y) for y in x['starts']),str(x['w']), *(li(x[k]) for k in ('u','v','o','i'))])+'⟩'
       for x in bs], '⟨0,0,0,0,[],[],[],[]⟩')
    src+=numbered(f'bank{g}ReceiptOrder',nb,'List ℕ',[li(x['order']) for x in bs])
    return src

if __name__=='__main__':
    import argparse,json
    from pathlib import Path
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('receipt',type=Path)
    p.add_argument('ledger',type=Path)
    p.add_argument('--receiver',required=True,type=int)
    j=p.parse_args()
    print(lean_data(json.loads(j.receipt.read_text()),json.loads(j.ledger.read_text()),j.receiver),end='')
