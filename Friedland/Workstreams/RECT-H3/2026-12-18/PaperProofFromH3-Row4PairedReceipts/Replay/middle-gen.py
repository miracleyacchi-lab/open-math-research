#!/usr/bin/env python3
"""Batch-generate unit/nested middle inputs from the exact ordinary receipt.
Uses the width-parametric W186 bank and W171 unit certificate proofs.
Receiver zero has two distinct nested donor owners, encoded in receipt order.
"""
import hashlib,json,sys
from pathlib import Path
from batch_inputs import lean_data,split_receipt
here=Path('/tmp/h3-paired-general186/middle')
raw=Path(sys.argv[1] if len(sys.argv)>1 else here/'PairedOrdinary186.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='28eff2d8a381e4a993a6ba113bfe2dd3d12e1d1cfbed30defff0d09971ad54fd'
df=json.loads(raw)
ledger=json.loads(Path(sys.argv[2] if len(sys.argv)>2 else here/'OrdinaryBankLedger186.json').read_text())
Z=split_receipt(df,ledger,0)
U,L,dec,B,bs=(Z[k] for k in ('unit_slots','unit_labels','decode','bank_slots','bank_specs'))
assert len(U)==32 and len(B)==12
assert [(x['m'],x['s'],x['t'],x['d'],x['w']) for x in bs]==[(43,44,43,16,27)]*7+[(43,43,43,15,28)]*5
assert all(x['starts']==[602,645,0] for x in bs[:7]) and all(x['starts']==[559,602,0] for x in bs[7:])
src='''import PairedOrdinaryThird0186
import SplitOrdinaryReceiptOrder186
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
noncomputable section

'''
src+=lean_data(df,ledger,0)
# Tail is stable proof template; the data are not elaborated into
# arbitrary per-seat proofs or a determinant calculation.
Path('PairedOrdinaryMiddle0187.lean').write_text(src+Path('tail.lean.txt').read_text())
