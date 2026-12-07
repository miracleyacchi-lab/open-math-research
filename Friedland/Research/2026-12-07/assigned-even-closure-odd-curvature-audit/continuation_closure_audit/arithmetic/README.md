# Independent finite closure arithmetic audit

Source commit: ed3741841196fa3acf1520eb2624d465b0ca8a50.

Pinned source files are in ../../continuation_closure_sources/.
The original scan is replayed without modification in this directory so
its generated uncovered.json does not replace the source fixture.

Both the unchanged source replay and the independent certificate audit
passed. See ARITHMETIC_AUDIT.md for the argument and exact scope;
certificate_audit.json contains all totals and the certificate stream
digest. Reproduce from this directory with:

    python -u ../../continuation_closure_sources/scan.py > scan_replay.log
    python -u check_certificates.py > certificate_audit.log

The second command explicitly expands every accepted disjoint schedule
and independently checks all final GUC certificates and parity predecessors.
It does not compute original Jacobian ranks or reprove geometric transfer.
