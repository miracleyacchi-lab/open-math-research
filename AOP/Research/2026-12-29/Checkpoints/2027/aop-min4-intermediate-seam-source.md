# Actual min-four intermediate aspect: closing the fixed two-cap lower-seam gap

Candidate independent-review source, with no new numerical rank computation. The physical constructions already accepted in CP1487 are unchanged. The enlargement below addresses precisely the region where the old cropped-three-core LOWER D gate can be negative and where the previous two-cap hypothesis C>=3A-B did not apply. Unlike a mere threshold reduction, it enlarges the allowed C/A interval. It does NOT remove the fixed-cap bound B>=2^120 N^20.

## 1. Literal theorem

Let N>=4 be an integer and B>=2^120 N^20, with
    (4,B,A,C), 3B<=A<=NB, 2(A+B)<=C<=3A-B.
Then every ordinary Segre rank has the expected dimension. This is a new scope; the old CP1487 proof only covered C>=3A-B. The inequalities imply the tensor is strictly in the balanced region, because C<=3A<B*4A-(A+B+1). Both actual adjacent criticals are treated, independently, over the original four physical factors. No external generic-rank oracle for a fused core is used. Conditional only on independent acceptance of this new consumer; all cited base geometry is already accepted.

Immutable dependencies:
- CP1487 PHASE.md = /tmp/aop-two-cap-source-0.md SHA256 ed7a60a34afea958d1b842c49e3698bd06f0afb355f5eca62f9c85cdb16d4f31 and AGGREGATE.md = /tmp/aop-two-cap-source-1.md SHA256 b374ffec5289d1dca44fc18b18bf2ecf040c48ea1c23d22ebd548af8efc101eb, inside /tmp/AOP-CP1487-Min4-Two-Caps.zip SHA256 172165b5b6ef682007a60fce02a1008c7eb12c0164ad7661e42fb097ab4c715e. The independent audit is /tmp/aop-min4-general-two-aspect-caps-independent-audit.md.
- Accepted physical local high-population (2,2,A,B') free-companion proof /tmp/aop-two-binary-free-companion-high-population-20270102.ZGcUTo/PROOF.md SHA256 fc4a0b9cdb59701c377582911912770db27101f56c8a88bebb27e5e5dfa2c604, exact condition (E), not only its near-square corollary §4.
- Accepted constant-factor-elimination local (2,4,A,B') arbitrary first-axis aux parity source SHA256 141e97bf4ddce814be58c9158dceaa9fe274bf92dac612a699c4e167bdf2e862, independent audit /tmp/aop-two-four-constant-factor-aux-elimination-independent-audit.md SHA256 d39814734d78a88ff22690565b8a2b32d3234f313e06e5d683b62e990be1a122. Low-pop t_i<=B' and d_i=1 children are the same independently accepted child providers as CP1487 PHASE §1, no extrapolation.
- Accepted CP1452 LONG-ASPECT.md §§1–3 and INDEPENDENT-LONG.md explicitly show that the actual BAD, weighted singleton, wrong-bracket two-plane/5BR constructions do not require t<=2B; they use physical owner capacities, relation support and actual local marked rank, and already work through t<=3.431B in the older comparable band. The revised global numerics below are necessary; we do not use its separate A<=3B assumption.

## 2. Literal critical arithmetic and local geometry

Use exactly CP1487 notation:
    M=4AB, G=A+B+1, S=G+C, R=floor(MC/S) or ceil(MC/S),
    TL=floor(2(M-R)/G), t=TL+1, s=t/2,
    δ=2(M-R)-G TL, κ=G-δ.
The only old inequality that changes is the LOWER bound on S. Here
    3(A+B)+1<=S<=4A,
so
    B<=M/S<4B/3.
Since |R-MC/S|<1 unless already equal, |(M-R)/G-M/S|<1/G. In particular s>=B-1/G and t<8B/3+1+2/G. Hence keep all earlier lower population guards (s>=.9B/N etc). For the binary true local T in TL-1, TL, t, t+1 and no-mixed shifted slots of size at most 8N from these, T< 8B/3+8N+3 < 14B/5, and t_i=floor/ceil(T/2)<7B/5+1. We may use the convenient uniform cap t_i<=1.401B, and shifted scalar own s'<=1.401B. These rational decimals are exact finite rational numbers; B>=2^120 N^20 makes every stated integer slack strict. The same shifts have all t_i>=.9B/N and s'>=.89B/N. In fact the much stronger lower B-4N-3 holds. Number of binary slabs floor(C/2)>=A+B; G<=2NB and S/G<4N exactly as previous. R>=1.33B^2, R<=(4-1/N)AB+1: the lower follows C>=2(A+B), MC/S> (8/3)AB-1 and A>=3B; the upper follows S<=4NA+1 from the old broader cap (alternatively here S<=4A and G>=A, giving R<=3AB+1). These imply all old roster positivity, residual magnitude and shifted same-sign count guards, since their proof uses only |W|<=S, C, G and primitive room signs.

Actual vertical B'=B-g where 0<=g<=B/(32N), so B'>=.968B. For binary width2 marked local (2,4,A,B'), split the ORIGINAL size4 axis physically into 2+2. For each child with own t_i and true other ordinary radials T-t_i:
- If t_i<=B', consume the same accepted low-pop all-U (2,2,A,B') source in CP1487.
- If t_i=B'+1, consume its same accepted d=1 source.
- If t_i>=B'+2, put d=t_i-B'>=2 and choose ALL companions free in the larger actual A axis, ℓ=d in free-companion condition (E). Indeed d<=.433B, A-B'>=2B, B'-d>=.535B>=3, and d_m=d-ℓ=0. Thus all the actual rank-two prefix elimination and pairing of the original proof apply with exactly its genuine disjoint row-pair labels and either binary aux direction. No need t_i>=A here.

The independent true child raw conormal count at zero first-axis aux is
    D_i=4AB'-2T-(A+B'-1)t_i
       >=3.872AB-5.6B-1.401B(A+B)
       =2.471AB-1.401B^2-5.6B
       >=2AB-5.6B
because A>=3B (2.471-1.401/3=2.004). Thus D_i>=0, floor(D_i/2)>=2A+B'-1, t_i>=3, and B'>=6. The accepted constant-factor-elimination source therefore repairs the odd intermediate one-dimensional defect by a true auxiliary tilt and proves actual all-U (2,4,A,B') on the enlarged band. Its pure aux rank-open proof and full actual label deletion do not depend on t_i>=A. This is precisely the previously used local width2 oracle, now with a justified higher own-population bound.

Scalar width1 vertical local is actual (4,A,B') with own s'<=1.401B. Split literal 4 into 2+2, actual own j_i=floor/ceil(s'/2)<=.702B<B'. Each true low-pop (2,A,B') child is actual ordinary+exterior radial independent since
    2s'+j_i(A+B'-2) <=2.802B+.702B(A+B)
       <=.936 AB+2.802B < 1.936 AB <=2AB'.
This gives original true scalar ordinary independence; add actual pure radial core products one by one in the common quotient up to full rank (genuine pure spanning). Thus actual scalar all-U. Shifted no-mixed counts also covered. Entire remaining vertical radial count is <=R<=3AB+1<4AB' and above own populations by the unchanged exterior budgets below. All genuine local marks and all auxiliary labels are the same actual ones in the parent construction; we have proved the local oracle on that precise mark type.

## 3. CP1487 PHASE adaptive and correct-sign capacities

Keep exactly LF=2^24 N^4, K=floor(m/LF), m=min(κ,δ), the accepted phase gate m²>=2^80 N^10 B, and all old Farey arithmetic, parity baseline, real donor/receiver physical bin controls, true room extrema and wrong-bracket transport. Their scalar proofs use only G<=2NB, m<=NB, the old slab count lower and S/G<4N, and the previous lower guard s>=.9B/N which is retained. In particular keep g<=B/(8000N), k_bin<=B/(2^16 N), M_nonstar<B/(400N), real row plane loads <A-8, private owners 4e_D<=2g and the genuine balanced actual per-binary μ/singleton cap. They imply all old actual LOWER guards on q_D, h_r, inactive triple and private owner counts (and h-D, a difference of actual signed per-col rooms and not of t upper). No old arithmetic sign choice changes.

The only old upper-population-dependent PHASE support check is h_r=(TL+δ_r)/2. Exact previous δ_r bound implies h_r<=1.401B+ .001B <1.403B (same δ_r margin formerly yielding <=1.001B; alternatively shifted scalar cap and δ_r<=.002B). Hence the actual wrong-bracket relation count plus quotient support is at most
    A+1.004B+10+1.403B < A+2.407B+10 < 4A,
since A>=3B. The actual two-plane active owner bounds and physical 5BR/8 reserved separator rows are unchanged: all active counts depend on M, k_bin and room/packet quantities, not on the increased owner complement. The same enlarged upper h_r applies to every correct-sign actual packet; relation count is smaller there.

Selected actual exterior ordinary labels bound changes from 16Kt<=32KB to 16Kt<45KB. Since K<=NB/LF=B/(2^24 N^3), combined actual exterior
    T_selected + F + E_D < 45KB + .0005B²+NB
       < .001B²+NB <R.
The last strict inequality follows B>>N and the retained R>=1.33 B²; moreover subtracting this bound from R leaves far more than 3B original ordinary owners. The exact per-slot exterior radial count, nonnegative and within R, is unchanged as a formula; we only enlarged the bound on selected labels. All old own-label capacity and rank-open requirements thus remain true. Final physical split Schur repair in the original CP1487 PHASE now proves both adjacent criticals throughout this interval whenever m² gate holds.

## 4. CP1487 AGGREGATE small-room exact capacities

Keep exactly L=4N², ρ=B/(2^16 N^4), 0<m<=ρ; all actual group allocation, actual dense tied owner labels, parity copies, same common anchors and actual group-limited access lemma. All derivative maps remain the same with literal own populations from §2. The old exterior source donor-variable controls and transpose greedy are only consumed on the same original physical tuple. Checks for h_g, q_D, source extension to kill other retained bases, Σr/v, active labels, row separators, actual parity bins, d=δ orδ+1, and min group reach use only old lower population, room and dimension bounds, all retained. In particular h_R-h_D cancels the increased common baseline t/2 exactly, so no extra common-kernel intersection assumption is made. To account for EVERY old upper h/t bound, use t<14B/5 and scalar baseline (TL+d)/2<1.402B whenever 0<=d<=ρ+1. Specifically:

Small κ: h_Rr<=1.4B+δ/4+L, max m_r<=1.4B. Replace old upper relation+h_R by A+2.4B+11Lk'+10L and full support by A+2.4B+14Lk'+12L, both <4A (the old extra term <B/100, A>=3B). In even t case the corresponding upper counts are A+2.4B+9.5Lk+14L and A+2.4B+12Lk+16L, also <4A. The actual number of selected original exterior ordinary labels is at most (L+1)t<3(L+1)B (the same selected source and target role lists); old F<=16NB, E_D<=NB+ρ+3 and recipient E_J unchanged, so actual total <80N³B<R, leaves more than 3B own ordinary labels. No new pure edge or separator support is introduced.

Small δ: old h_R<1.402B. Full nested physical support+common complement now at most 1.4B+B/(2N)+.001B+60N² <4A, using the same comparison 2k_max≤B/(2N)+6 and d<=ρ+1 (old formula used h_R<=B+d/2; replace B by1.4B). Old exact h_sink=(TL-d)/2 has the same lower bound and an extra .4B only in its upper support estimate; full support+h_sink<=1.4B+6Ld+10 <4A. The actual same-separator capacity, common 3d retained row quotient, home/foreign actual edge and free exterior mappings, and actual rank-open support do not change. Their stated lower owner spare and source parity-bin counts all increase with t and the same small d. True h_R-h_D comparisons are differences of fixed signed quota counts, unchanged. Keep source exterior E_D and receiver E_J; selected T<3(L+1)B, F<=64N³B. Thus the old upper total <80N³B<R still holds (64N³B+3(4N²+1)B+NB+2Ld+2L+1<80N³B), and at least 3B actual own ordinary capacity remains. Old true singleton preinject/prefill and min live-component reach bounds involve only δ,κ,G,L and lower t, so all exact transfer dimensions and signs unchanged.

Therefore the identical accepted actual aggregate local joint witnesses are valid at the new t as each explicit required capacity holds, with exact new all-U vertical actual oracle. The original finite open intersections and physical owner-rate coupling and final Schur establish both true criticals on all these tiny rooms.

## 5. Complete exact seam union

For direct same-sign/zero cases §2 exact local oracle applies. If positive m<=ρ, §4. Otherwise m²>B²/(2^32N^8)>=2^80N^10 B by the original B>=2^120 N^20 guard, so §3. Every ordinary rank follows by deletion/adding original points from the adjacent actual criticals. This proves exactly the stated new seam, conditional on independent acceptance, with no repeated finite tensor check.

Coupled with accepted CP1487 this extends the bounded-two-cap long regime continuously down to C>=2(A+B) on A>=3B; C=3A-B is the exact shared endpoint. Coupling to previously accepted short/medium source on A<=C<=2(A+B) and, if independently accepted, the new K≈B/2 all-H marked source for high C can further enlarge the ALL-C comparable ratio cap, but those separately scoped consumers must be checked and are not claimed here. In particular arbitrary A/B without B threshold, arbitrary minimum and general AOP remain unstated.
