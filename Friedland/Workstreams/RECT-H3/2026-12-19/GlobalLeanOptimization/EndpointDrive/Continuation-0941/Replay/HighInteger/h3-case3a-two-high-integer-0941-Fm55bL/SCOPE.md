# Combined official residual: A17, integer low, d=2, high integer subset
Base Git commit 7d2255bbc82ecc4853700cc51072b3ee53edcdd3
plus accepted OfficialAfterCase3aTwoInteger0941 (D2) and high integer Valid.
The high integer subset uses exact 13≤a, L+10≤E, 2E≤3b and
(R−c)(L mod (E−L))≤RL−Ec. Remaining high points can fail this slack test.

official_after_case3a_two_and_high_integer_0941 :
  H3Exact ↔ Ends scopeAfterCase3aTwoAndHighInteger0941

The proof also transfers the new (13,44,421;506) witness to Live/Cap
immediately after D2; the witness is disjoint because D2 implies E=L+2
whereas it has E=L+11. Previous A17 and integer low cuts remain in scope.
No change to the official theorem's meaning or to the high-case guard.

Strict 3.431 s (3,340,768 KiB); independent 4.118 s (2,921,856 KiB).
Shared lock wait 35 s; only propext, Classical.choice and Quot.sound.
Only the new combining module was compiled; previous accepted modules
are pinned inputs. No official submission or push was performed.
