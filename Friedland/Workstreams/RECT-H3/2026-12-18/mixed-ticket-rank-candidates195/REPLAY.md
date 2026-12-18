Run the predecessor source emitters first, but use the corrected exceptional_ordinary.py from this packet. Use exceptional_rank_charts.py
with REPO, WITNESSES.json, --lean-out NUMERIC, --chart-out CHARTS and
--coverage-dir COVERAGE. Then run exceptional_bind_charts195.py
WITNESSES.json OUTPUT. The output includes independent per-chart
Lean modules and a final comparison per overlapping seat.

The new check_graph195.py traverses imports in dependency order, locks
heavy Lean jobs, and continues independent targets after a blocked one.
Only strict and independent kernel completion with the standard axiom
audit is a pass. The external pin must cover all external .olean and
toolchain provenance. Do not import unverified outputs from a prior run.

A proof source that exceeds the cap is still a draft and must be reduced
or split; do not raise limits to turn a failed compilation into an
apparent certificate. No official checker was run here.
