# Item 4 terminal-band probe (16,78,139;751), receiver 0

Status: arithmetic replay verified; **Lean sources unverified**. No Lean
process was started. This packet does not close the receiver or format.

The pinned NEAR12 emitter identified 722 seats across the format with
no multi-ticket seat. Receiver 0 is tied for the largest count of
terminal-only pure columns (272), and also has the largest masked count
(151). Its 46 seats have width 32, with 32 unit seats and 14 bank seats.
The third quotient has a 93-dimensional head and 46 exterior seats.
The exact mask/slot readbacks use the same roster across this receiver.

The bundled source uses the checked deduplication pattern: it aliases
bank raw rows to the arithmetic receipt and defines the typed seat
from the bank seat rather than reproving table equality. It appends
`terminal_probe_exact`: at seat 17, column 16, raw middle 687 and
third evaluation 689 have owner 14 and cannot use the diagonal, leading,
or tail branch (terminal interval [687,704)). Audit also checked all
terminal products against exact pivot cutoff and paint. Source for the
named proof still needs strict elaboration and replay.

Inputs were obtained from pin `1660eff1a996e3ec08a68beabc19a621409667b0`
with the published receipt emitter (no numerical rank matrices).
`receiver.json` retains exactly its selected receiver and global metadata,
`audit.json` records per-receiver counts, and `SHA256SUMS` binds generated
Lean source and replay inputs.

Source recipe (all paths to the same pinned shared sources):
1. Run `emit_catalog.py REPO 16 78 139`; select `receivers[0]`, retaining
   the outer fields, and serialize using compact JSON plus newline.
2. Run `gen_input.py receiver.json --receiver 0 --out .`.
3. Run `emit_bank_lean.py receiver.json > PilotA16B78C139R0Bank.lean`.
4. Run `gen_middle.py receiver.json PairedCatalogPilotMiddle190.lean --receiver 0 > PairedCatalogInputA16B78C139MiddleR0.lean`.
5. Run `gen_pilot_wrappers.py receiver.json PairedCatalogPilotTags191.lean PairedCatalogPilotReceiver190.lean --receiver 0 --output .`.
6. Run `python3 bundle.py . . 0 --share-raw` and append a newline plus
   `TerminalProbeWitness.inc`. Verify `sha256sum -c SHA256SUMS`.

For the eventual Lean run, check `PairedInputA16B78C139.lean`, then
`PairedInputA16B78C139Bands.lean`, then
`PairedCatalogBundleA16B78C139R0.lean` under the memory guard, each with
strict Lean and independent kernel replay. The six stage files are
also retained as a fallback; do not compile both paths routinely.
