# Characteristic-five merge count: arbitrary-order boundary refinement
2026-12-18. Partial paper result, not a full proof or Lean verification.

Dependency: KAHN-DUAL-MERGE-CHAR5-BOUNDARY-20261217.md, Lemma 2, equation (2), Theorem A. Use its notation: p=5, dual support t, outside dimension q, active outside support s>=5, leading local degree d0>=n-5, Q nonzero and LQ=0. The outside restrictions of the n-1 companions span the q-dimensional outside space. By the pair criterion and reconstruction, each outside restriction is a_i C+u_i, where u_i is zero or supported on one coordinate. For each active coordinate j let m_j count the nonzero residuals there.

For every pair of distinct active coordinates a,b, the merge with weights (1,-1) is admissible since s-2>=2. Theorem A implies m_a+m_b>=3. Each inactive coordinate must have a residual, by full outside rank. Consequently sum_active m_j <= n-1-(q-s)=s+t-1.

Claim: sum_active m_j>=2s-1. If all m_j>=2 this is immediate. Otherwise choose a minimum m_a. If m_a=1, every other count is >=2, giving 2s-1. If m_a=0, every other count is >=3, giving 3(s-1)>=2s-1 for s>=2. Thus t>=s. This excludes the reconstructed characteristic-five boundary whenever t<s, without an upper bound on t. In the equality case t=s>=5, the zero case is impossible (3s-3>2s-1), and all counts must be exactly one 1 and s-1 copies of 2. Every companion then has a nonzero singleton residual, and every inactive coordinate has exactly one residual. These are necessary conditions, not a contradiction.

The previous t<=4 exclusion is a special case. The new statement does not address d0<n-5, s<5, or t>=s. The minimum-order deficit is exactly one by restriction to a smaller invertible minor; deficit>=2 branches are vacuous for minimum-order counterexamples.

Literature checked: Open Problem Garden https://www.openproblemgarden.org/op/the_permanent_conjecture ; Yang Yu 1999 https://doi.org/10.1006/jcta.1998.2904 ; Yang Yu 2026 preprint https://www.preprints.org/manuscript/202603.0035 ; recurrence https://www.preprints.org/manuscript/202608.1194 (gives doubled rank >=ceil(3n/4), stronger asymptotically than earlier chat 2n/3 bound). No claim of historical priority. No full independent audit of dependency chain or computational/Lean verification in this turn.
