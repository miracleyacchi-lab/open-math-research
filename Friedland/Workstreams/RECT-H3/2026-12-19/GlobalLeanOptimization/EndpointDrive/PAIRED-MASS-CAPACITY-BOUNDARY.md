# CENTERED paired: what the checked delivery witness does and does not supply

## Local exact obstruction

For a physical bank with (M=5,d=4,q=0), write (T) for the secondary bit positions in its single head band. The actual ordered secondary labels are
`1 + #(T ∩ [0,j)) + (if j∈T then d-j else 0)`, for (j=0,1,2,3,4).
Take (T_1={1,2}) and (T_2={0,3}). The entire row is:

| Secondary bits | Integer mask | Ordered secondary labels | Sorted labels | Extra mass |
|---|---:|---|---|---:|
| 1, 2 | 6 | 1, 4, 4, 3, 3 | 1, 3, 3, 4, 4 | 10 |
| 0, 3 | 9 | 5, 2, 2, 3, 3 | 2, 2, 3, 3, 5 | 10 |

Both witnesses have the same head count 2 and tail count 0; the head token values are (8,6,4,2), so (6+4=8+2=10). Both are within the protected band. The opposing primary bank can have constant labels (5,5,5,5,5) by using no secondary bits. With 5 slots and capacity 9, its maximum opposite-sorted pair is 9 with (T_1), but 10 with (T_2). Equivalently, at complementary thresholds (t=5) and (K+1-t=5), the two padded counts have sum 5 for (T_1) and 6 for (T_2). There is no zero padding in this example. This is an exact local arithmetic obstruction to capacity invariance under an arbitrary existing mass witness; it is **not** a counterexample to existence of a capacity-safe choice or to coverage of any actual CENTERED shape.

## Exact next bridge, not another geometry proof

`CenteredGroupedWidthRange.grouped_mass_of_range` gives a checked receipt lookup, key equality, and `PacketSpec.mass`, whose witnesses are strictly increasing maps into the two retained bands. The interval check alone cannot decide which witness is capacity-safe.

The physical projection of any such witness is constructive:

1. Let (M=`FloorRoster.size r i`), (k=M-q), (f_C=min(mathrm{force},d)), (f_T=min(mathrm{force},q)). Under the keyed physical conditions (qle d<kle M), (mathrm{force},mathrm{chosen}in{0,1}) (and chosen implies force), use the head positions (f_C+p(i)) and the tail positions (k+f_T+q(j)) for the increasing picks (p,q). Add position 0 when (f_C=1) and chosen, and position (k) when (f_T=1) and chosen. Here the tail pick map (q(j)) is distinct from the tail length (q).
2. The positions are increasing, distinct and in their protected bands. Set the physical Nat mask to the sum of (2^u) over these positions. In `Mathlib/Data/Nat/BitIndices.lean`, `Nat.bitIndices_sum_map_two_pow` and `Nat.mem_bitIndices` make the selected positions exactly equivalent to `mask.testBit`. Use successor cubed for true / secondary and successor squared for false / primary, as in the checked literal Plan. The two labels are distinct and complementary when (4le a). No new physical slot permutation is introduced.
3. For either band of length (n), a true bit at local position (j) contributes (d-j) to its own extra weight and adds 1 at each of the (n-j-1) later positions. Its contribution is therefore (n+d-1-2j). This is exactly the two stride-2 token table and the forced contribution in `rawPacket`. A straightforward list induction on `ticketEach` proves this identity, then `raw_physical_ticket_list` transports it to the actual painted labels. In each bank the two complements have total extras (M d), because a pair of per-position extras is (v,d-v) with (0le vle d).
4. Identify the phase target with (Y_i=U_i+lambda), match the receipt key to the actual roster/capacity scalars and use `delivery_from_one_balance` with demand at receiver (i+2mod a). It gives (M_i d_i-Y_i+Y_{i-1}=X_{i+2}+mathrm{slack}_{i+2}). Thus `grid_of_same_plan_runs`' mass premise follows after converting those same physical moments with `moment_from_actual_runs`.
5. Still required: for a **single simultaneous family** of chosen witnesses at all donors, prove the capacity premise of `grid_of_same_plan_runs` (or the bounds of a verified capacity gate on these same weights). Either commit to a deterministic pick/split rule and check its exact capacities on the remainder, or use sound bounds uniform over all eligible choices and keep exact checks only when those bounds fail. A capacity receipt from a different mask cannot fill this premise.

This records the arithmetic boundary and the constructive handoff. The numeric table here is exact and elementary, but this note is not a new Lean verification or a claim of full paired coverage.
