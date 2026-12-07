# Independent paper audit: cyclotomic rank and marked norm

Date: 2026-12-08 JST. Research notes, not Lean verification.

## Retrieved prior source

`Erdos1052/Reports/cyclotomic-active-rank-20261208/PROOF.md`, immutable
commit `30845a8933dce8f0512246d144537e1009dcb519`, blob
`a3e05d7b9ba935385893c8d0f0ce41b15d9dfbe7`, from
`miracleyacchi-lab/open-math-research`.

I independently checked the paper arguments and found no mathematical defect
in their stated actual-E scope:

1. The primitive-order argument correctly uses a lower packet in the SAME
   dyadic layer and squarefree ordinary source supply. It is not a generic
   assertion about arbitrary prime divisors of cyclotomic values.
2. For n=b*d, R=rad(d), m=n/R, the identity
   Phi_(2n)(beta)=Phi_(2R)(beta^m) and the signed binomial product over t|R
   are correct.
3. Adjacent gaps >=J split an exact zero sum into exact zero clusters when
   the integer coefficient norm is strictly below beta^J. The divisibility
   argument works even with repeated actual exponents.
4. A deepest changing marked row has fixed positive descendants, so its
   value is K*t^s-1 with K>1 after reversing the nonzero direction. A positive
   zero propagates to a true root by continuity. Multiple marked occurrences
   of the same variable do not invalidate choosing a deepest changing row.
5. In the source-only signed-binomial lemma, maximal |s| and the root with
   angle pi/|s| force any canceling factor to have the same |s|, radius,
   slope sign, and positive source exponent. Distinct combined source
   exponents therefore exclude cancellation, including negative slopes.
6. The Cramer/Hadamard bound and the replacement of the common-scale source
   column are valid. The original independent-mark count bound N<=H0+r is
   valid only in the binary specialization, as the manuscript states.

This is a paper review, not re-execution of the original finite regressions.

## New marked norm: independent verification of the other agent's proof

Let selected independent marked row factors be x_i in a complete positive
forest. Grouped marks use the same variable at several occurrences. All
actual row multipliers are at least 2. Let T_v be the product of frozen
smooth multipliers in a subtree, omitting marked own-base factors. Assign
each marked occurrence a factor 2, except a marked pure leaf (f=x-1), which
receives factor 3. Let K_v be their product in the subtree.

The invariant is

    ||f_v||_1 + 1 <= K_v T_v.

For an unmarked leaf f=M-1 this is equality. At an unmarked internal node,
write A_i=K_i T_i>=2 for its children. Then

    ||f_v||+1 <= M prod(A_i-1)+2 <= M prod A_i,

because M>=2 and prod A_i-prod(A_i-1)>=1. At a marked internal node with
f=D*x*prod f_i-1, D prod A_i>=2, and

    ||f_v||+1 <= D prod(A_i-1)+2 <= 2 D prod A_i.

At a marked leaf f=D*x-1, the norm plus one is D+2. This is <=2D for D>=2,
and equals 3 for D=1. Thus the exceptional factor 3 is needed only for pure
marked leaves, not all pure marked rows.

Including the direct cross-source factor gives

    ||P||_1 <= C_mark beta^H0 gamma^W,
    C_mark = 2^r (3/2)^ell,

where r counts marked OCCURRENCES and ell counts marked pure leaf
occurrences. For independent marks r is their number; for grouped marks
r=sum g_i. In the five-source case all frozen cross factors D are even,
so ell=0.

All previous rank proofs remain valid with

    J = H0 + F + ceil(log_beta(C_mark * 2^M * gamma^W)) + 2.

The old 2^N factor is removed. Nothing here bounds H0, W, M, r or ell.

## One-mark primitive common-scale bound

Let exactly one row of own height h be marked. Freeze all other own heights
and all cross heights. Put T0=beta^H0 gamma^W, including direct cross charge.
The exact source polynomial is

    P(x)=A*x-B,   A>=1, B>=1, A<=T0, B<2*T0.

To prove this, write kappa_j>=2 for each ancestor's frozen multiplier times
the product of its off-path child labels. Let C0 be the direct source
factor times the other root labels. The slope is

    A=C0*(prod kappa_j)*gamma^w_v*(prod immediate child labels).

Every frozen subtree root is at most the product of its smooth row
multipliers, so A<=T0. The intercept is C0 times a suffix-product geometric
sum in kappa_j, each >=2. It is strictly below
2*C0*prod kappa_j<=2*T0. The zero-ancestor case B=C0 also satisfies this.

For a primitive packet Q=Phi_(2R)(beta^m), R odd squarefree, m>=1,
Q congruent 1 modulo beta^m. Therefore

    beta^min(h,m) divides B+1,
    beta^min(h,m) <= 2*T0.                         (A)

This holds also when R=1.

If R>=3, put x=beta^m and D=phi(R)>=2. The Mobius formula gives

    Q/x^D = prod_(t|R) (1+x^(-R/t))^mu(t).

Its denominator exponents are distinct positive odd integers. Thus the
denominator product is below
exp(sum_(k odd>=1) x^-k)=exp(x/(x^2-1))<=exp(2/3)<2.
Consequently Q>x^D/2>=beta^(2m)/2.

If h>=m, (A) already proves beta^m<=2*T0. If h<m, h<=m-1 and

    beta^(2m)/2 < Q < A*beta^h <= T0*beta^(m-1),

so T0>beta^(m+1)/2>=beta^m. Hence for EVERY R>=3,

    beta^m <= 2*beta^H0*gamma^W,
    m <= H0+W*log_beta(gamma)+log_beta(2).           (B)

There is no dependence on radical cardinality, forest cardinality, or
binomial count in (B). It controls m=n/R, not n.

For R=1 the size argument using D>=2 is unavailable. The correct universal
conclusion is instead

    beta^m <= 2*T0^2.

Indeed h>=m gives beta^m<=2T0 (and T0>=1); h<m gives beta^h<=2T0 by (A)
and beta^m<Q<A beta^h<=2T0^2. The weak inequality is necessary: the
beta=2,m=1,h=2,T0=1 configuration has Q=3 and attains equality. Thus a
strict R1 inequality would be false without an additional exclusion.

For beta=2, R=1,m=1, the genuine forest consisting of prime 3 has H0=W=0,
h=2 and realizes beta^m=2*T0^2. This is outside original H2 but essential
for correct general statements.

## Historical comparison

Read targeted ledger records at lines 1390ff (primitive-radical gap),
2591ff (local primitive-index cap), 2722ff (root disks), 3676 (existing
individual-row half bounds), and the two preceding rank records. Those
older local resultant/order results can be stronger for n itself. No claim
of archive-wide novelty or blanket superiority is made for (B). Its narrow
advantage over the immediately preceding common-scale rank theorem is the
absence of the 2^omega(R) additive norm cost in the one-mark case.

Original H2 remains unresolved.
