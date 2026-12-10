# Triple receiver index repair

Exact target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. In new_active, the reverse direction uses l : Fin 3. When t=i, the bound for the new-row index is literally l.val < 3. The diagnostic job 148943679479 (run 48484820609) reported a mismatch between l.isLt and l.val < (if True then 3 else 1). Replace the simp proof after subst t by change l.val < 3; exact l.isLt. This uses definitional reduction of the reflexive Fin equality and preserves the original index map, the actual receiver rows, and every theorem statement. No rank or genericity hypothesis changed.

The subsequent telescope remains sum_t loss(t,i)+rank(finalRows(i))=g+2, since every receiver has g common sender rows and two extra rows at its own label. Summing gives g(g+2). The repair is not a proof of the outstanding arbitrary-width overmark theorem.

PairGroupedDetector and ActualLocalMatrixBridge already contain newer candidate corrections to the observed older diagnostics; do not overwrite them. Latest manual satellite cross/jet embeddings still require reverse orientation transport, aggregation and concrete maps. The earlier strict builds do not validate these new sources. PR 227367 open, head ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f, 98 files, zero check runs at read time. No official write.
