# Two-receiver lower seam: proof and replay

## Lean-checked

1. PacketDuoSlots, Rows, Picker, Supply, Receiver, Cycle, Atlas. The first
   centre has t early and u late labels, with t+u=d+1. The other centre
   has n>d. All d other first-centre labels occur in the true donor
   kernel selector. A pair is sent to the colour of its earlier label.
   The primary receiver takes late-late products and the monochrome
   centre; the secondary receiver takes all products evaluated at early
   labels, and only the early crosses plus the ordinary row at each late
   evaluation. Two distinct donors give complementary loads on each slot.
   The cyclic construction uses *one* label order, centre and colour map.
   **lower_divisible_complete** combines five new t=3 certificates with
   the prior 1,639 keys: all 1,644 strict triples with 13≤a≤24, b≤64,
   L+5≤c≤2L−6 and a dividing R have bounded-grid witnesses.
2. PacketShiftPrefix, Supply, Slots, Picker, Receiver, Permute, Test, Gate.
   The first centre may be larger than d+1. All early labels really
   occur in the ordered prefix at every late evaluation; witnesses for
   the other d−t labels are extracted, not postulated. The complementary
   receiver currents have derivative weights d−t, d, d′, t′. Each also
   consumes its ordinary row. Matching a suffix and a prefix yields
   four exact overlap tests. **Shift.permuted** allows heterogeneous donor
   sizes and arbitrary permutations subject to the displayed arithmetic
   and separation conditions. **Shift.gate** is the compact +2/+3 test.
3. PacketShiftSample, Residues. **Shift.Sample.representative** proves
   an existence statement, one genuine example for each pair (a,i) with
   13≤a≤24 and 1≤i<a, R mod a=i. That is 210 distinct nondivisible
   witnesses. It does not prove all triples in a residue class.

## Reproduction and scope

Compile the named PacketDuo and PacketShift modules in order, following
the previous packet modules. The arithmetic sample is generated as
follows, using only Python 3's standard library:

    python3 generate_shift_samples.py > sample.replay
    cmp sample.replay PacketShiftSample.lean

The search is untrusted. Each stored witness is checked with Lean's
kernel, not native code. The optional --all-plans switch emits broader
candidate data, not proved coverage. No search failure establishes
impossibility. The full nondivisible lower complement remains open here.
