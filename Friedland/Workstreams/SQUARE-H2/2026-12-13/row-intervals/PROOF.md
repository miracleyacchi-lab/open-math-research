# Row intervals and evaluation of the Gram certificate

For matrices A and X of size n modulo 1009, band A X l s tests the packed product identity at the indices i with l≤i<l+s, restricted to i<n. It accepts an arbitrary proposed inverse. Correctness depends only on verified products.

For s positive, the intervals starting at 0,s,2s,…,floor(n/s)s cover every index. Assign i to floor(i/s). The final interval is allowed to be empty. The all_bands lemma proves equivalence to the complete product test even when the last interval is short or empty. The banded_iff lemma proves the corresponding equivalence for the full local and common tests of a profile. It uses the same candidate throughout the intervals. Results for unrelated candidates cannot be mixed.

The theorem exact_of_mixed accepts a direct bounded witness for some indices and banded certificates for others. Its domain is the earlier list of 87 cases. Counts87 evaluates this list in the kernel, giving 262 local checks, 87 common checks and 131566 rows. These totals precede the subsequent binary certificates.

Pointwise uses Matrix.diagonal_mul to avoid a dense matrix product when scaling rows. The proofs point_eq and point_total_eq identify both the local and the global matrices. The theorem point_checks identifies the resulting predicates at every positive interval size, and indeed at size zero, though only positive lengths may be used to infer the rank condition.

These theorems certify how to assemble checks. They do not prove any of the individual numerical products. A full direct reduction for the smallest original case (10,17) stopped with signal 9 even after raising the memory allowance. Verifying only the first row of the dense local product for (8,33) also stopped. The binary certificates described separately use an independent rank test for the same target.
