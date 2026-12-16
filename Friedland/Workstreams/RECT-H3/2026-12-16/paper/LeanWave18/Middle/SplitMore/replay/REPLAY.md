Build MidSplitData2, MidSplitData3 then MidSplitExtra in the same flat
environment including MidSplitGate. In a scratch copy of replay/:

    python3 emit_more_split.py 2 split2
    python3 emit_more_split.py 3 split3 split4 split5
    cmp MidSplitData2.lean ../checked/MidSplitData2.lean
    cmp MidSplitData3.lean ../checked/MidSplitData3.lean
    python3 tallysplit2.py >counts && cmp counts tallysplit2.log

Optional untrusted solver replay with each C++ file compiled -O3 -std=c++17:

    ./split17native 2 <unresolved17C >out2
    ./split17shift 3 <l2 >out3
    ./split17shift 4 <l3 >out4
    ./split17late 3 <l4 >out5

The solver plays no role in the Lean proof. The combined earlier named
routes and these 70 extra keys leave 221 in the diagnostic complement;
independent witnesses are not included in this census.
