Validate SHA256SUMS. Reuse the frozen Wave107 components; no large fresh
dependency build was run in this addendum. Compile Trace124 then Route125
and Price126 in import order using the pinned Lean/Mathlib, warnings as
errors, and a single job. Replay changed modules with leanchecker -v.
The two verification phases and their separate resource readings are
preserved. For the unsubmitted formal reduction consult CapDraft/README.md.
