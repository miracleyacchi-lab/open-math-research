# Half-turn shadow of a sign-split binary frontier (2026-12-13)

Paper partial result for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, especially R2.H2, also its 8|e sibling and general UPN. Initial main cd6f285dc759f9f7a51d945537c8dd0715c1a3e2. Official R3/R2 main blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8/f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 read. Prior coherent-frontier-rigidity, mantissa-cycle-sieve, postcharge-period-blocks credited.

## Canonical word

Actual binary-source state Ap=2^k+d, A odd, gcd(A,d)=1 and d positive odd. Pure unary p'=2^h p-1 fixes A, d'=2^h d-A. Low interval 0<d<A has unique next height h if it continues there. This is the odd-residue return of doubling on canonical negative-power orbit containing A-2. Complete period has height P=ord_A(2). All circular phases occur.

Ordinary primes not 5 (designate 5 a hub if present). A pure increasing prime path has at most one even h after its possible initial 3: mod3, input2 requires even h and gives1, input1 requires odd h and stays1. Three complete periods imply all h odd. In single-five with 5|A, two periods suffice: initial p>3 uses one-even bound; if p=3 then 3 does not divide A (other frontier primes and residual 5-powers exclude 3). P even gives p_end-p_start=2^k(2^P-1)/A divisible by3, impossible at later prime. No 3-last requirement.

Write alpha=h1mod4,beta=h3mod4. Mod5 allowed transitions: 1->1(alpha),1->2(beta),2->3(alpha),3->3(beta),4->2(alpha),4->1(beta). Outputs0,4 cannot occur (ordinary primes not5; p'+1=2^h p). Thus beta alpha alpha possible only at first input4. For A>=9 canonical A-2 has two consecutive unit heights. Mixed cyclic word with alpha alpha has cyclic beta alpha alpha; two whole copies impossible. Hence all h1mod4 in these repeated blocks. Two copies of all-alpha word start at p1mod5, all other residues surviving <=2 alpha edges. Canonical return gives 5|(2^P-1)/A. If A=5^w T, w>0, 5 coprime T, LTE gives v5(P)>=w and v5(ord_T(2))>=w since ord_(5^w)(2)=4*5^(w-1). Some prime r|T has 5^w|r-1 (order lift at r!=5 adds only r-powers), so T>=2*5^w+1.

## Sign-split shadow, arbitrary complementary product

Let A=M T, odd coprime M,T>1, P even, and half-turn 2^(P/2) equal +1 on one factor and -1 on the other. Canonical least positive residue d0=-2^(P/2) mod A satisfies d0=jT+delta with delta=+/-1, 1<=j<M, jT=-2delta mod M, gcd(j,M)=1. Indeed d0=delta mod T and d0=-delta mod M; j=0,M excluded. Set x_i=2^i j mod M. Subsequent ordinary residues divided by A are frac(x_i/M+delta*2^i/(MT)).

If all h1mod4, successive ones in the ordinary binary digit word have gaps 1mod4: doubling carry1 iff next remainder odd. Thus substrings 101,1001,10001 forbidden; their dyadic intervals form J=(17/32,3/4) (internal dyadic endpoints impossible with odd denominator). For every i with 17M<32x_i<24M, avoiding J after perturbation requires
- delta=+1: T<=4*2^i/(3M-4x_i)
- delta=-1: T<=32*2^i/(32x_i-17M).
A smaller perturbation cannot leave J, even allowing wrap. Minimum over M-orbit bounds T independently of prime magnitudes, number of factors, or period of A.

For M=q^w with 2 primitive root modulo M, all unit orbits meet J: for M>=11 length7M/32>2 gives two consecutive integers, at least one unit; M=3,5,7,9 use x=2,3,4,5 respectively whenever full-unit hypothesis holds. Hence T<=32*2^(ord_M(2)-1). In particular M=5^w gives log2 T<=4+4*5^(w-1). The same proof applies to an incomplete all-alpha low fragment if cumulative exponent interval contains half-turn phase and following ord_M(2)+5 doubling steps; forbidden pattern lies wholly in fragment. No claim all fragments cross it.

## Actual single-five root-ending chains

Choose a bottom-up order separately for each binary root, processing it last. On its maximal unary chain ending at that root, other frontier primes are the other actual binary roots, product T dividing 2^a+1. For T>1 each factor has v2(ord(2))=v2(a)+1, so T coherent. A=5^w T is coherent if w=0,T=1, or v2(a)=1. Otherwise half-turn signs on 5^w,T opposite. Apply shadow bound M=5^w to repeated low blocks.

Exclude all w=1,...,5 for these incoherent repeated blocks. In addition to T>=2M+1, jT=-2delta mod M, signed shadow cap, canonical A-2 followed by unit updates reaches A-2^m, m=floor(log2 A). Next height >=5 if all h1mod4, thus 15A<16*2^m. Test exact canonical word. Python signed min caps/congruence progression/accelerated return and independent Node first-hit bound/inverse T scan/ordinary doubling agree:
w M maxcap compatible signed pairs after mantissa filter survivors
1 5 23 2 0 0
2 25 94 2 0 0
3 125 110376 886 74 0
4 625 886 0 0 0
5 3125 545600 265 20 0
Allow 3|T and even drop coherence of T at final screening. Analytic reduction covers unbounded T before finite checking; synthetic arithmetic, not H2 solutions. Both implementations twice matched.

Thus any incoherent repeated root-ending low block has w>=6, 2*5^w+1<=T<=32*2^(4*5^(w-1)-1). Coherent repeated blocks use prior Fermat theorem: at most two exceptional edges in at most one such block per chain. At most L2 root-ending chains, so all repeated root-ending low blocks with w<=5 contribute <=2L2 exceptional edges (classified in each root-last order). Not all K.

For any fixed residual cap w0>=1 only at repeated blocks, define B=5^w0*32*2^(4*5^(w0-1)-1). Incoherent repeated blocks have A<=B. Fixed A canonical visits k=1+P*l,l>=1,p_l=(2^(1+P*l)+A-2)/A. Choose odd prime q|p_1, D=ord_(q^(v_q(A)+1))(2). Each l=1 mod D gives q|p_l. Increasing primes allow <=1 such visit, so <=2D-1 consecutive visits. D<=q*A<=A*(2^(A+1)+A). Including partial periods at most A*(2*A*(2^(A+1)+A)+2) low edges. At most w0 distinct positive levels <=w0 per chain. Bound on this part of K: L2*(2+w0*B*(2*B*(2^(B+1)+B)+2)), independent total charge and side-prime magnitudes. Not a bound on entire K.

## Status

General sign-split lemma applies to arbitrary moving hub sets and factor counts when one sign class is a prime power with full doubling unit orbit (or any modulus with relevant orbit hitting J). Three repeated periods force all-alpha even with repeated 3. Both e parities and 8|e sibling. No cap on w, non-root chains, single periods, arbitrary incomplete/high/mixed updates, leaves, K,a,e. No new official closure, Lean/kernel/axiom/checker/submission. Parent and both child definitions read; PR metadata request failed, whole tree/lease/priority audit incomplete, effort split not measured. Attempted w6 timed out and not used; initial Node BigInt type issue fixed before final replay.
