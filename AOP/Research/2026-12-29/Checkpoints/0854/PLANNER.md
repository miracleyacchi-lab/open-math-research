# Arithmetic planner for heterogeneous-width physical transfer gates

2027-01-01 JST. Separate exact arithmetic consumer of the heterogeneous actual mixed transfer addendum SHA256 f09b24a97e0621783207d6d580f0a79acaa6a85207c96fd6dff4f51b801c6d61. No proof of rank from counts alone; require its independent acceptance and true local rank sources at every assigned group. No enumeration of κ partitions or g widths.

## 1. Variable-width donor to binary receivers (upper)

Donor width v, own z, actual surplus κ=zℓ−vH>0, local J full; deletion actual kernel k_del dimension from exact local rank. Put b0=ℓ−κ+k_del (nonnegative, dim ker pi_l^*). For expected-rank deletion b0=max(0,ℓ−κ). For binary receiver same actual population t, deficit δ=2H−tℓ>0 and CP0825 probe gate h0=(t−δ)/2, valid parity/dims. Given j assigned receivers, necessary inequalities for this sufficient strategy are
    j δ<=κ,   b0+(j−1)δ<=h0.
If b0>h0 capacity zero; else capacity min(floor(κ/δ),1+floor((h0−b0)/δ)). All binary receivers with same t,δ assigned within donor-specific capacities (sum >= receiver count), by integral count allocation, no search over individual marks. If receivers varied t/δ, use exact sequential prior row w formula (not claimed same constant capacity). All donors must true saturated, nonreceiver groups full. No lower conclusion.

## 2. Binary donor multicolumn to width-v receiver (lower)

Given total R, ell=B+C−2,H=BC−R, donor binary population d, surplus κ=dℓ−2H, receiver arbitrary width v, population t_Q, room δ_Q=vH−t_Qℓ>0. Let w actual upper bound on earlier embedded donor-image dimension in this receiver (for j_total identical κ donors w=(j_total−1)κ). If assigning one donor at a time, use the actual w of the chosen order or worst preceding sum. Define
    A2=2 v B-v d-2 t_Q.
Column room for part κ_r is (A2−v κ_r)/2. Need actual receiver vertical mixed full-column rank (for known width2/3/4 local theorem, require v<=t_Q<=min(B,C−g) plus vertical room>=0). Need donor mode local proof d>=4, d<=B,C−g, all common S/U conditions. For positive w and κ, A2>0 required (if A2<=0 no positive column coker part possible).

Part inequalities from actual Rado gate with common k=(d−max κ_r)/2:
    v k >= max κ_r+w,
    δ_col,r >= κ_r+w for every r.
Equivalently
    (v+2) max κ_r <= v d-2w,
    (v+2) max κ_r <= A2-2w.
Let Pmin=1 if d odd, 2 if d even, and Pmax largest integer of d's parity <= floor(min(v d−2w,A2−2w)/(v+2)). If Pmax<Pmin, reject. Since Pmax<d, same parity ensures k>=1. A decomposition into g positive integer parts κ_r of parity d with each<=Pmax exists iff
    g Pmin<=κ<=g Pmax, κ≡g d mod2.
Proof: start all Pmin and distribute even increments up to common capacity, exact. No partition search.

Other bounds on g:
- d<=C−g and t_Q<=C−g (vertical local source known for own<=core min), so g<=C−max(d,t_Q). Also d,t_Q<=B required as usual.
- internal receiver room δ_vert=δ_Q−Σδ_col,r>=0, equivalent g*A2 <= 2δ_Q+vκ. This is exact with δ_col,r=(A2−v κ_r)/2.
- physical labels external to BOTH groups: R−d−t_Q >= Σν_r=(g d+κ)/2, or g <= floor([2(R−d−t_Q)−κ]/d).
- number of parts g<=floor(κ/Pmin). Thus
    max(1,ceil(κ/Pmax)) <= g <=
       min(C−max(d,t_Q), floor((2δ_Q+vκ)/A2),
           floor([2(R−d−t_Q)−κ]/d), floor(κ/Pmin)).
Choose least integer g in interval satisfying parity: d even => κ even; d odd => g≡κ≡(B-d)+(C-d) mod2 (actual κ=dℓ−2H guarantees compatibility). If none reject. Allocate parts as above and choose active subsets d_r=2k+κ_r<=d, true fixed labels by proof. All actual independent/coker inequalities now met, subject to the local source shape/domain checks and generic-core gate. No partition enumeration, no width scans, no rank inference without mathematical source.

If identical donors d,κ are assigned to one receiver of width v, feasibility monotone decreasing in j (w=(j−1)κ). Find maximum capacity by exact integer binary search j from1 to floor(δ_Q/κ); only evaluate the arithmetic formula and local domain gates. For known vertical local source of width v<=4, checking t_Q<=min(B,C−g) is monotone in g and included above, so interval test complete for this sufficient strategy. If multiple receiver capacities sum>=identical donor count, distribute donors by capacities and apply proven actual simultaneous quotient avoidance. If donor types differ, each pair's exact w-order condition sufficient; this note does not claim a single count rule optimizes arbitrary heterogeneous allocations.

For v=2 this reduces exactly to the previous parity-part planner (A2=4B−2d−2(d−1)=4p+2, δ_Q=ℓ−κ), g internal room floor(ℓ/(2p+1)), generic local own t_Q=d−1. Width3/4 recipients now use actual mixed local proofs, not ordinary pure-rank results alone. Lower independently proved, separate upper still needed.

This planner consumes the independently audited local rank and physical transfer theorems when their exact gates/scope hold. It is arithmetic evaluation, NOT a claim of full AOP coverage, nor a necessary condition for all possible first-axis transfers. Preserve old single-width planner and source records. No H3 or Lean changes.
