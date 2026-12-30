# Moving central full mixed local rank: odd advance, even shift, even m, mixed-triple partial-row completion

30 December 2026 JST. PAPER theorem, no Lean. This extends audited moving families to odd t and even s, even m at explicit progression, including a genuine mixed-triple schedule with many underadvanced owners. No arbitrary parity/nonperfect exterior/global all-rank claim.

Take m≥2 EVEN, s=2u≥2 EVEN, m1=m+s even≥4, m2=m1+1 odd≥5. Let t≥3 ODD, a=m+t+2. Choose positive odd L,

    Kc=m2 L (odd), Ku=m1 L (even),
    k=2m1 m2 L, p=mk+k/2+s,
    e=m1(Kc−1)=m2(Ku−1)+1, e0=k/2−s,
    h=Ku+s t (even), H=Kc+Ku+s,
    qc=(Kc−1)/2, q_B=qc+Ku/2+u−1, c=q_B/3, d=h/2.

Require

    L≥s+1, 2s t≤L+s+3,
    H≤e+1≤k, q_B positive multiple of3,
    R=k/2−s(m1+t)>0, s t<k/2, k≥6s,
    C≥p, N=C−p≥3k, k divides N e0.

These explicit gates are sufficient; q_B congruence not asserted possible for every m,s. Then for EVERY q_ext≥0 true mixed local expected rank min(akC,p(a+k+C−2)+kq_ext).

## 1. Under-perfect 2Ku packet via sharpened no-baseline pair count

The audited 4-core TwoOwnerRemainder PairedMixedCompletion theorem applies to h_U=2Ku, q_U=Ku−1 odd, h_U=2q_U+2≤e+1. Its selected pair+constant Cauchy base is literal and fixed. In odd q case the remaining pair class demands have NO baseline lower bound (all selected vars killed): only MΓ assigned unselected coordinate counts, sum E_U=e+1−2Ku≥0. #pairs=Ku=q_U+1≥q_U. Use sharpened contiguous-high cyclic load lemma: Q0=q_U,R0=2 coprime, balanced convolution can be achieved with all W floor/ceil(E_U/q_U)≥0. Hence previous conservative E_U≥q_U² gate unnecessary in this particular no-baseline case. Choose class counts MΓ accordingly, true final residual rank via same large-node coordinate U limit and base-generic U rank opens. This is a literal strengthening of prior proof, not generic subspace assumption. Under packet PERFECT since e−1=m2(Ku−1), k=2m2 Ku, so Ku2·(e+k−1)=k(2Ku+q_U). Thus 3Ku−1 actual probes both full and independent.

## 2. Common schedule and perfect supports

Initial E=t(k−1)+e, t odd and s t<k/2 so underadvance count k/2+s t=m2 Ku+s t, complete p−under=2m m1 Kc+s−s t. Full F=mt+(t−1)/2, common nested A_(t−1)⊂A_t schedule actual (m≥2 sufficient). Separate 2m m1−1 complete supports of size Kc (odd-K exact perfect packet with qc probes because Kc e=qc k). Separate (m2−1)/2 underadvanced supports of size 2Ku (m2 odd) each perfect by §1. Remaining actual joint support has h=Ku+s t underadvanced, Kc+s−s t complete, total H. Size L≥s+1 and 2s t≤L+s+3 ensure enough complete owners (for h/2 two-under mixed triples below). All supported ranks physical common opens.

Use same joint nested 4-core reduction: A/A_(t−1) dim m+3, e3=A_t/A_(t−1), m−1 outside row kills, k−H virtual labels, e4⊗W remainder. True B residual e each H; C free offdiag only h underadvanced. First h−1 true e3 probes and mixed e3+e4 on those h give C solve and h selected-only constant B rows. Need B rank min(He,q_B k+h).

## 3. Genuine pair-of-under triple base

H=2q_B+3=3(2c+1). Partition into d=h/2 mixed triples (two under, one complete), other pure. Feasible because 2s t≤L+s+3 means 2h≤H+3, i.e. d≤(3c+3)/2≤2c+1. Repeated g each triple, selected Q rows coordinate, q_B pure e2 probes. Each selected coord plus one same-g virtual Cauchy node kills complement H−3=2q_B; its extra constant selected row at under kills its opposite under mate, leaves complete mate. Unselected coord assigned triple uses two Cauchy nodes to kill complement, leaves3. Common physical U,u0 rank proof same audited two-under triple joint theorem. Residual per-class min demands MΓ+1 mixed (with one extra scalar for complete owner), MΓ+2 pure (uniform). Choose MΓ based on available E0=e+1−H, balance min demands within1 (even if E0 insufficient to raise every mixed baseline, still difference≤1). Every virtual activation row with c distinct active triples gives q_B independent scalar evaluations, true U full columns and disjoint coefficient pools; mixed after min activations leaves one complete-owner scalar.

## 4. Correct partial-row schedule even with many mixed classes

Let s_classes=2c+1, d mixed, Ppure=s_classes−d, Ltot=Σ min demands, Ffull=floor(Ltot/c), rem=Ltot mod c. Reserve rem distinct classes for last partial activation: choose AS MANY PURE as possible, then if rem>Ppure choose f_m=rem−Ppure mixed. Decrease their degree by1. Remaining sum cFfull, every degree≤max min demand≤2min≤Ffull because min≥1 and s_classes≥2c+1. Explicit cyclic assignment gives Ffull full rows with c distinct classes. All non-reserved mixed classes complete, leaving d−f_m singleton complete-owner scalar lines.

At last partial row rem active classes, spare q_B−3rem=3(c−rem) owner-column slots:
- If f_m=0, all mixed completed. Fill spare with as many completed singleton lines as fit; if fewer, all residual saturated in partial row. 
- If f_m>0, then rem>Ppure≥(c−1)/2 (using d≤(3c+3)/2). Thus 2rem≥c−1 (indeed strict where needed), and completed mixed singleton count
      d−f_m =2c+1−rem ≥3(c−rem).
  So fill EVERY spare slot with one completed mixed singleton from distinct inactive class. Newly completed mixed in partial row leave their singleton scalars afterward. No wasted row capacity.

Choose actual coefficient a_j separately on disjoint coordinate pools of active classes and selected completed singleton classes, nonzero on each such residual line. Active owner columns distinct ≤q_B; same U fullspark and Loewner factors nonzero, so exact independent rank. Remaining completed/new singleton scalar variables each in distinct class's complete owner, batch q_B per virtual row, last partial saturates. All rows full rank until saturation, prefix any available node count; actual Q rank restore as before. This proves total B rank min(He,q_B k+h) despite d possibly larger than c+1. No arbitrary mixed demand subspace inference.

Arithmetic

    H e = q_B k + k/2 − s m1,
    H e −q_B k−h = R>0.

Thus combined lower k(q_B+h) independent.

## 5. Upper B and exact full mixed rank

Upper pure B q_B+1=qc+(Ku+s)/2. Partition Kc perfect support plus remainder Ku+s. Since L≥s+1, (Ku+s)/2≤(Kc−1)/2=qc. Audited odd-K nearinteger all-h theorem at q≤qc gives expected full rank on remainder (remainder e/k=(Ku+s)/2−small). Common original B rank opens, earlier C solve; joint full at q_B+h+1. 

All perfect supports and joint lower/upper add with separated actual last-column supports and common original rank opens, residual difference R∈(0,k). Exterior exact central theorem a−m=t+2≥4,N≥3k,e0/k central and PERFECT N e0/k; per-unowned w=t+1 base and external full/independent, common generic opens. Thus q_base=(k−1)F+N(t+1), total exact adjacent external critical counts

    q_low=q_base+(2m m1−1)qc+((m2−1)/2)(2Ku+q_U)+q_B+h+N e0/k,
    q_high=q_low+1.

Lower independent upper full, every q_ext by subset/extension. Uniform global middle split gives expected r=(b/k)p when k|b, unbounded denominator. Scope explicitly even m,s, odd t and L/q progression, perfect exterior; no generic arbitrary odd-t or nonperfect claim.
