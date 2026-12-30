FA width chunk 13×21 — SOURCE ONLY

Input: bounded contiguous prefix of the archived FA positive candidate DP TSV.
Only 5 lines inspected, 3 rows in this width: ranks 166,171,172. The DP lookup
uses exact rank and literal a,b; it returns NONE elsewhere. Neither completeness
of the archived positive list nor actual positivity is assumed. The accepted
executable equality checker rechecks DP at actual cHigh, so an invalid or missing
proposal cannot falsely exclude a row. Prior tested FA13×16 and FB25×25 witnesses
are not repeated here. No old or new branch arithmetic was evaluated.

Proof workflow (after actual ingredients accepted and ordered bounded slot):
1. Use accepted oldArithmeticNumeric2039 as keep filter; exact FA old keep
   necessity is oldArithmeticNumeric_of_postFA2039. This is only necessary.
2. Choose actual oldCheck and actual positive paidCheck. Every old hit must
   imply ¬ExactRowGuard PostDPFA. The old done1161 connector is accepted; the
   pending actual scanV/Hall checker is a candidate source of such old proofs.
   Do not infer anything from failure of a candidate old test.
3. Every paid hit must imply either actual P at literal cHigh with separately
   valid1160 P (GuardedCover branch), or preferred exact guarded row GridSpan
   (direct Box193 branch). Actual new geometry theorem acceptance is mandatory.
   A tuple in a planning ledger alone cannot discharge this proof field.
4. Only with these soundness ingredients and approval for a SMALL local check,
   prove `chunkCheck2039 actualOldCheck actualPaidCheck = true` by a strict
   kernel proof (e.g. `by decide +kernel` if viable). That is the real local
   arithmetic certificate; it remains an explicit argument in this template.
   If it fails, the uncovered arithmetic rows are still only unresolved
   candidates, NOT true residual counts. Do not silently assume `verified`.
5. The checked proof can construct a one-width WidthShard and exact restricted
   GuardedCover or Box193 theorem via the generic actual OneWidthChunk consumer.
   This proves only width 13×21. Global FA closure still requires complete width
   metadata and actual checked local certificates for every required width.

No Lean run or new theorem acceptance has occurred for this source package.
