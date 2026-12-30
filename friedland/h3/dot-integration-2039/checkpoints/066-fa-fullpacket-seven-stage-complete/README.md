# Accepted seven-stage arithmetic and physical index certificates — FA 13,13,35;r101

Status: strict Lean 4.33.1, exact type probe, standard3 axioms only, independent verbose leanchecker exit0 for all seven stages. This is a literal arithmetic/physical-label and seat certificate only; it is not yet GridSpan or an exact true FA residual-point closure. The physical cofactor/owner matrix proof belongs to the FA lead.

Literal plan JSON unchanged (all 13 owners, 13 receiver groups, 178 reserved incidences and 889 filler incidences).
Data, Labels, Groups, Reserve, Seats are the exact five accepted stages from the earlier partial archive. Their checksums are unchanged. The former global quadratic final filler inj check failed; that failure was preserved separately and is NOT in this accepted proof chain.
The replacement uses FillData's 13 receiver-shard inverse single-site checks (seat*16+local, owner and reserve exclusion), then final generic injection/exclusion theorem. No repeat of the failed quadratic proof.

New checks:
* FAFullPacket1335FillData: strict33.525s maxRSS2033112KiB; K26.778s maxRSS1789628KiB.
* FAFullPacket1335: strict2.829s maxRSS1693492KiB; K2.631s maxRSS1440244KiB.
* Separate SeatsTypes and final Types probes exit0 (2.010s, 1.618s), exact names and standard allowed axioms recorded.

Restore the pinned existing Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11cda51a86af692955474.
Put the verified stage .olean files and sources on an isolated LEAN_PATH before the pinned Mathlib package roots, validate SHA256SUMS then use independent leanchecker -v under shared lock. The exact commands for the initial five and new two are included. On a fresh machine, reproduce the relative workspace path expected by run_fullpacket_repair2039.sh or configure equivalent paths; no unverified substitutes. The generator script split_full_packet_lean2039.py reflects the historical first split; do not regenerate the obsolete global quadratic final module. The accepted final and FillData source in this archive are authoritative, reproduced by gen_full_packet_filler2039.py. Prior failed archive remains separately immutable.
