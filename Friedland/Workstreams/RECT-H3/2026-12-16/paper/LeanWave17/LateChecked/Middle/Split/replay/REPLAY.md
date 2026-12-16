# Three independent partial destinations

Use the same flat environment as Wave17. After the preceding Mono package
build MidSplitTest and MidSplitData (small arithmetic-only files),
MidSplitSupply, MidSplitSlots, MidSplitReceiver, MidSplitGlue, MidSplitGate.
MidSplitSupply keeps the original full donor kernel while separating
a proper binary packet by its centre. The monochromatic complement can
now use a third destination, with an explicitly checked fifth distinct
participant at each receiver. Slot capacities use either separate end
slots or simultaneous cost accounting. Neither route assumes geometry.

In a scratch copy of replay/ run:

    c++ -std=c++17 -O3 split17.cpp -o proposer
    ./proposer 0 <unresolved17B >out0
    ./proposer 1 <split0left >out1
    cmp out0 split0 && cmp out1 split1
    python3 emit_split.py split0 split1
    cmp MidSplitData.lean ../checked/MidSplitData.lean
    python3 tallysplit.py >counts
    cmp counts tallysplit.log

The deterministic positive tables, not the heuristic C++ search, are
trusted only after Lean's kernel verifies them. The outside list is a
diagnostic complement relative to the preceding named gates and this
one, not a formal proof of exhaustive coverage, a disproof, or a claim
that independent witnesses are unavailable.
