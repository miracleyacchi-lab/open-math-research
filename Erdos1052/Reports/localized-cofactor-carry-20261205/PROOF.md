# Localized cofactor carry inequalities (2026-12-05)

Status: unconditional mathematical lemma under the exact unitary-perfect equation E; NOT a proof of H2. No Lean kernel verification claimed.

## Setting and scope

E: (2^a+1)(5^e+1) prod_{p in S}(p+1) = 2^(a+1) 5^e prod_{p in S} p, with S a set of distinct ordinary primes outside {2,5}. Ordinary-prime valuation on each side gives exactly one supplier for each ordinary prime. Child edges go to strictly smaller ordinary primes, hence complete ordinary descendant trees are disjoint and rooted at the ordinary primes of the two sources.

Let beta be 2 or 5, gamma=7-beta, Q=beta^n+1, or Q=(beta^n+1)/(beta^m+1) with n/m an odd integer >=3. Assume Q divides the actual source. Keep any subset J of the ordinary roots of Q. Let C=Q/prod_{i in J}p_i>1. For every vertex v of the kept complete trees put h_v=v_beta(p_v+1), w_v=v_gamma(p_v+1), and P_v(Z)=gamma^w_v Z^h_v prod_{children u}P_u(Z)-1. Write P=prod_{i in J}P_i, A=1 in the full source case, A=1+Z^m in the quotient case, B=AP, and R=CB-Z^n-1.

P_v(beta)=p_v by induction, hence R(beta)=0. beta is coprime to C. Write H=sum h_v, W=sum w_v, F=prod_v(1+1/p_v)<2; cancellation gives beta^H gamma^W=QF/C, and deg P<=H. For beta=2 full source C>=3, so beta^H<2Q/3<=beta^n. For beta=5 full source, a nonempty forest has gamma^W>=2 and beta^H<Q/C<beta^n; the empty forest is immediate. For the quotient Q<beta^(n-m), hence beta^H<Q<beta^(n-m). Therefore deg B<n. R has degree n, leading coefficient -1, and nonzero constant term CB(0)-1.

## Local carry theorem

Write the nonzero terms of R as sum r_i Z^d_i, 0=d_0<...<d_s=n. For i<s put g_i=d_(i+1)-d_i and t_i=beta^(-d_(i+1)) sum_{k<=i}r_k beta^d_k. Since R(beta)=0, t_i is an integer. Since the partial sum is -1 modulo C, t_i=-beta^(-d_(i+1)) mod C, so t_i !=0.

Let ||B||_<T=sum_{d<T}|[Z^d]B|. For every integer 1<=T<=n take j with d_j<T<=d_(j+1). With t_(-1)=0, r_i=beta^g_i t_i-t_(i-1). Summing triangle inequalities gives
  |t_j|+sum_{i<=j}(beta^g_i-1)|t_i| <= 1+C||B||_<T.
In particular
  (beta-1)T <= C||B||_<T.
If rho_C(d)=min{|z|: beta^d z=-1 mod C}, each |t_i| may be replaced by rho_C(d_(i+1)) in the stronger first inequality. With l=j+1, AM-GM also yields
  l^l beta^T <= (l+C||B||_<T)^l.
These estimates hold at every threshold, not merely at the final degree.

## Eligible-vertex and root-subset bounds

For a vertex v let s_v be the sum of the h-values on its path from the root (including v). Expanding P as signed monomials indexed by ancestor-closed subsets I, its term from I has magnitude gamma^(sum_I w) and exponent sum_I h. Every vertex contributing to a term of degree <T has s_v<T. Thus
  ||P||_<T <= sum_{I:sum_I h<T}gamma^(sum_I w)
              <= prod_{v:s_v<T}(1+gamma^w_v).
For each root i write L_i(T)=||P_i||_<T (or use the displayed upper bound on that tree). These quantities are >=1: P_i(0)=-1 for beta=2, and is odd for beta=5. Truncated coefficient norms are submultiplicative. Write kappa_T=1 for a full source, and 1+1_{m<T} for a quotient. Then
  (beta-1)T <= c0 kappa_T prod_{i notin J}p_i prod_{i in J}L_i(T),
where c0=Q/prod_all_roots p_i. If c0>1, optimize over J to obtain
  (beta-1)T <= c0 kappa_T prod_i min(p_i,L_i(T)).
For c0=1, the same holds if some L_i>=p_i; if all L_i<p_i, multiply the right side by min_i(p_i/L_i), since at least one root must be omitted. This also works when L_i are replaced by any >=1 upper bounds. No uniform bound on the omitted factor is assumed.

## Full five-source consequence

For beta=5, Q=5^e+1, c0=2. Define Y_i(T)=sum v_2(p_v+1) over vertices in tree i for which s_v=sum_path v_5(p_u+1)<T. The inequality 1+2^w<=3^w for w>=1 gives
  2T <= prod_i min(p_i,3^Y_i(T)),  1<=T<=e.
In particular sum_i Y_i(T)>=log_3(2T). For any real B0>=1, omit all roots <=B0:
  sum_{i:p_i>B0}Y_i(T) >= max(0, log(2T/prod_{i:p_i<=B0}p_i)/log 3).
The sum is integer, so its ceiling is valid. At fixed B0, replace the product by the product of all ordinary primes <=B0 to obtain a uniform lower bound. Along any sequence e->infinity and thresholds T->infinity, 1<=T<=e, the cross-charge at eligible vertices outside those small-root trees must diverge. This result is a necessary localized distribution constraint, not an absolute upper bound. The coarse terminal bound e<=3^Y/2 is not claimed to improve earlier global bounds.

## Limitations and verification

The estimates apply to arbitrary positive exponents and finite disjoint complete forests satisfying E, with no height, branch count, X, root-size or exponent cap. Binary c0=1 is handled by omitting a root, but the complementary factor can grow. Thus the necessary inequalities do not establish an absolute bound on a or settle H2. In particular a uniform upper bound on the localized weighted coefficient majorants (or some incompatible family of lower bounds) is still missing.

Exact Python/SymPy audit: 21 local source packets (9 full, 12 quotient), 51 cofactor subsets, 201 carry prefix checks, 630 threshold checks, 193 subset optimization checks, 1818 independent ideal-majorant checks, 7 five-source early-charge checks, 3 strict coarse-majorant clipping improvements, and 3 known E controls outside H2. Repeated runs byte-identical. Finite regression only; no claim of universal proof by testing. Prior ledger comparison: joint-carry-width and cumulative-charge-frontier; novelty is localization at arbitrary thresholds and complement/root-subset optimization, not the underlying tree encoding or carry recurrence. No literature-priority claim or archival-wide reproof. No Lean acceptance or official submission.
