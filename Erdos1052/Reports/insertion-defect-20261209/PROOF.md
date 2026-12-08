# Exact insertion-defect obstruction (2026-12-09 JST)

M/C/P/O. Exact assigned target remains b9ea54b770ec502f2dc5884bfa3e4178546b9985. This is a comparison theorem, not an absolute H2 bound. Start ledger e631067c394e2a4ae34eee996e7ef587ec90f949; workflow fb9b51954cdb05c7853fc7ecf13157b5167c76a1, verification fee1ace03945d460fdcefe86e70a28de4395f539, source pointer 2af18641bc79b67323f67bc34727402349b5560e read. Exact H2 all filters and both e parities retained. Targeted overlap review: WQO extraction, close inclusion, nested prime alphabet, gcd-core migration, unit-row compression. Not an archive-wide independent reproof or priority claim.

## Defect transport

For the actual binary source of exact E, R=product of ordinary roots, c=v5(2^a+1), X=c+sum w, Y=floor(log2(5^X)), sum h=a-Y, 5^c R=2^a+1. Each row is p=m product(children)-1, m=2^h5^w even. Compare two such forests, allowing integer intermediate recomputations; only endpoints are prime forests. Retain old multipliers. Insert a unary row of pure multiplier t=2^h immediately above a vertex q, replacing its label by tq-1 in the old parent. Local defect d=tq-q'=1. At an unchanged ancestor p=Mq-1 (M includes siblings), d'=tp-p'=M d-(t-1). M>=2. At the changed root multiply defect by B, product of other roots, to obtain global D=tR-R'. Call insertion safe if first ancestor M>=2t-2, or if above an old root B>=t-1. Then D>=t-1. Every t=2 insertion is safe.

More generally graft a new pure binary subtree with root r and total multiplier t (r<t by induction) as extra child of q. Local defect is (q+1)(t-r)-(t-1); safety follows if (q+1)(t-r)>=2(t-1). If added as a separate component, D=R(t-r), safe if this is >=t-1. This includes arbitrary large multipliers and branch sizes. At an existing multiplier increase by t, local d=1-t, with the same upward recurrence (not necessarily safe).

## Exact comparison

For a nonempty sequence of pure edits t_j with successive root products R_j, T_j=prod_{i<=j}t_i, T=T_s, D_j=t_j R_{j-1}-R_j, telescoping gives T R_0-R_s=sum (T/T_j)D_j. If both endpoints have equal direct c, old cross charges unchanged, all added charges pure, X,Y agree and a_s=a_0+log2 T. Source equations yield 5^c(T R_0-R_s)=T-1. In particular all-safe edits are impossible when c>0 since their defect is >=T-1. For arbitrary edits as described the exact weighted surplus identity is
sum (T/T_j)(D_j-(t_j-1))=-(1-5^(-c))(T-1).
Thus when c>0 negative surplus must occur, with weighted negative magnitude at least (1-5^(-c))(T-1). This requires no global cap on topology, side labels or edit multipliers. Failure of a safety test is not sufficient for a solution.

## Unit subdivision antichain

If all edits are unary t=2, c>0 is impossible. For c=0 every defect must equal1. Since labels >=3, B=1 forces a single root. d'=M d-1=1 with d>=1 forces d=1,M=2 at every ancestor, so every insertion is along the maximal top pure unit chain (no siblings, no mixed charge). Extending this chain, even by subdivision inside it, preserves its bottom subtree and its old ordered labels; the new genuine prime forest contains the first new label 2R_0-1. But R_0=2^a+1 is an ordinary prime. Odd a forces a=1 (R_0=3), and the next label5 is excluded. Even a gives 2^(a+1)+1>3 divisible by3. Contradiction. Hence no two exact binary forests at fixed c are related solely by unit subdivisions preserving original smooth multipliers, even allowing numerical relabeling of ancestors. Dickson yields finite patterns on any fixed skeleton with fixed remaining multipliers; earlier unit-row compression already covers this conditional finiteness, not newly counted.

General #1052: the cofactor obstruction applies to any fixed odd C>1 with C R_j=2^(a_j)+1 and a_s-a_0=log2 T, including other repeated odd primes under a fixed aggregate outgoing binary charge. For C=1 the unit exclusion for even a still holds, but the a=1 next label5 may be allowed in the general problem. No general fixedness proved.

## Verification and limits

Local deterministic exact Python 2 byte-identical runs: 7200 edits (1103 unit, 3574 grafts, 1804 multiplier increases, counts overlap), 4916 safe, 2073 negative-surplus, 57 equality checks on unit edits, 1200 sequences (118 all safe), 2514 exact scalar source checks. Synthetic forests are not H2 witnesses. Full executed audit.py SHA256 3294eae8555969abebac251841f80f9f8dd8b396573f8535e04bc355d2d65067; output SHA256 9767d58b18039ed04ac1565d901d0e1a7c27531a5304e44affe983db0dce15ce; full local proof a8d9e8d65b73aeb1771197d095837b34531ea39e0592b2e46876540886d624e9. Uncompiled arithmetic draft SHA256 1d3208c24d3bd0868fe8145280e995d40f1b3f466ce215eb442d25922c6bcefd. Lake missing, exit127. No official checker, acceptance or new verified Lean count.

Kruskal extraction on (p,h,w) does not imply unit-only edits, and increases of matched h or arbitrary grafting can allow negative surplus. Fixed skeleton is not forced. Bounded-X general fixed-e finiteness and unbounded-X general case both open. No uniform a bound or percentage increase. No old-fork or official submission action.
