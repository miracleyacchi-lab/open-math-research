# Compact arithmetic generator: all 495 retained finite schedules

## Exact scope and status

This is a source-size and checking-cost simplification, NOT an analytic proof eliminating every finite check. It preserves the original point counts and original geometric pair/triple gates. No old source deleted, no Lean kernel validation or official submission claimed. Source pin 0e2323817585028f8410938a76c58b8648ea39fd. The source endpoint files EvenAnchorIntegration.lean (blob 30c8fee1ecb3409bda53c2ffce807fed0ca6d9b5) and OddFiniteIntegration.lean (blob b90b993e64a0e78ab2ea4ed2d735140904a74d46) contain exactly 372 even and 508 odd scheduled formats. Subtract the 385 formats in the earlier uniform region (a>=32 or a>=21 and m>=2a). The exact remainder is 232 even +263 odd =495. Literal exceptions are not counted in these sets and are not asserted solved by this generator.

## Common construction

Set L=2m-2, D=a+L, r=ceil(am^2/D), v=m^2-r, sigma=rD-am^2, eps=av mod 2. Let s=floor(a/2), b_0=0, b_i=2i+(a mod 2) for i>0. The first block is of size 3 for odd a and 2 otherwise. Set N_0=S_0=c_0=0 and N_s=r,S_s=0,c_s=sigma. Interior slack is nondecreasing, of parity eps and at most sigma. The following four encodings suffice:
- mode 0: c_i=eps, N_i=floor(b_i*v/L);
- mode 1: c_i=shift, N_i=floor((b_i*v+c_i)/L);
- mode 2: c_i=eps+2*floor((sigma-eps)*b_i/(2a)), same shifted N_i;
- mode 3: encode individual c_i as digits in base sigma+1, same shifted N_i.
Always S_i=b_i*v+c_i-L*N_i and k_i=N_(i+1)-N_i. Then d_i*v+S_i<=k_i*L+S_(i+1) by nondecreasing slack; all required actual carry values and row counts still get checked.

Pack S_i using a cap G in 2..6: put q=floor((S_i/2)/(G*(G-1)/2)) groups of size G, then pack the remainder with groups smaller than G. There are only 35 possible remainder entries across all caps; these are explicit in the Lean decoder. This is a valid packing even when it is not globally minimum-cost. Select caps by a path over feasible consecutive boundaries; the cap digits are encoded base 5 (digit G-2 at position i). The generated row consists of incoming groups plus enough singleton groups to reach k_i, actual maximum incoming/outgoing group size, and H=2*Gout for an odd triple, max(1,2*Gout-2) for a pair. No arbitrary matrix data.

Search priority: unshifted formula, increasing constant shifts, proportional slack, then nondecreasing individual slack. The decoder does not run the search; it receives compact witnesses. A failed search does not imply tensor defect. All 495 retained cases succeed, with counts 392/71/13/19 by mode. Only 19 require individual slack digits. These counts were reproduced also with the earlier full minimal packing, and with the 35-residue greedy packing used here. No optimality claim.

## Exact audit

The literal 9-column Counts rows are independently regenerated from the six integers for each code. The audit checks total rank, incoming and outgoing group bounds, real point/carry counts, the pair scalar condition, the original triple head condition, and every pair rank gate. Where the ambient rank gate is not enough, the script in this run independently enumerated ALL feasible c,x,y,z, compared their exact maximum with the endpoint formula, and checked against E. It tested 1094 nontrivial gates and 146937 feasible rank tuples. The total number of generated rows is 5399, containing 48591 scalar entries, replaced by 2970 encoded scalars plus the shared remainder table. This is a 93.9% reduction of raw scalar entries, NOT a byte or Lean RAM measurement (some encoded integers have multiple digits). The CSV is 9997 characters. The original dispatch list still needs a proof of coverage, and the old geometric lemmas need strict checking.

All odd head gaps in this finite replay satisfy 3m-2k>=a-5; minimum observed is 14. The head-gap theorem in the companion package gives an analytic deduction from all valid schedules and applies independently of the finite audit.

## Lean use

CompactCarry.lean contains the decoder and the actual 495 codes. The intended soundness adapter checks exact original Valid/numeric through the endpointTest implication, not native_decide or an external boolean asserted as fact. A compact encoding is not itself a proof. Preserve all old schedules until the new arithmetic checks and their geometric endpoints pass strict Lean validation. No new theorem about tensor rank beyond the already covered finite formats. No claim that the previous 385 analytic cases are kernel-certified.