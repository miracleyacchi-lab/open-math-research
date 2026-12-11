# Executed verification and provenance
2026-12-11 JST. All results below are from actual local container execution. Pinned selected prior arithmetic gates unchanged; not a comparison against every historical result.
- scan_new.py: 44252 total, prior 44193, flexible-high-only 44193, low-node extension 44195. Two low-node additions (269,311;r432),(300,347;r482).
- borrow.py: 48/59 accepted, 11 outside; bundles.py: 54/59 accepted, all remaining d=1; five d=0 outside. MILP used as integer-certificate search only.
- export_certificates.py: independent exact layout validation 54, diagonal slots 18679, serialized compact JSON 577846 bytes. Large JSON not committed; saved after regenerating layouts, distinct from claiming identical solver runs without verification.
- verify_borrow.py: 96/96 limit coefficient tests at 1000003,1000033; 12/12 actual reduced ranks.
- verify_bundles.py: 108/108 limit coefficient and bundle rank tests; 16/16 actual reduced ranks at finite tau_L=tau_R=1, both primes. Verified actual EL/ER inverses, annihilation, stacked ranks, literal base shifts, offblock power identities, right diagonal formula, full combined transfer+diag rank.
  Actual reduced formats (b,c,r), both primes:
  (123,142,197) 216/216
  (199,231,320) 595/595
  (201,233,323) 576/576
  (230,267,370) 760/760
  (261,303,420) 945/945
  (277,322,446) 1128/1128
  (279,324,449) 1104/1104
  (300,347,482) 1026/1026
- Boundary-family formula-level checks, not full original matrices: m60 (2126,2433;r3403), 33 borrowed, 30 poles; m61 (2161,2473;r3459),44 borrowed,31 poles; m100 (3526,4033;r5643),33 borrowed,50 poles; all pass at both primes. Pure color gate false. Boundary checks use single-color allocation.
- plane_test.py: first invocation used prior executed sparse-only formula outside its intended regime; caught mismatch at (4,5,10). Corrected the code to branch to the proved dense formula for n>=b. Rerun 58254 arithmetic profiles (even a=4..40,b<=60,c<=3b, strict target),1994 pass,3228 perfect,929 perfect pass. 9999 explicit family controls. 22/22 literal supported ranks at GF1009/1013 for (4,4,5),(4,4,6),(4,4,7),(4,5,6),(4,5,7),(4,5,8),(6,6,7),(6,6,10),(6,7,8),(8,8,9),(10,10,12). Predicted positive defects: (4,4,7)2,(4,5,8)3,(8,8,9)4; all other controls zero.
- Remaining d=0: (245,319;r415),(257,334;r435),(278,362;r471),(288,375;r488),(300,390;r508). All have previous finite certificates. No universal statement for them from this theorem.

Archive: friedland_adaptive_bundles_and_plane_20261211.zip, 145057 bytes, 26 files, CRC checked; SHA-256 775f7415961f78485ce4763c656538a55611962974bccda85eebb375ce1f5511. Contains actual scripts, logs, layout certificates and unchanged prior dependencies. No large generated matrices.
Executed source SHA-256:
scan_new.py a1bd0ae15c7c63e0dab0ab8f82364c6dae107deff4fc7e692f25e2c7e8cc4cfb
borrow.py b2f69088a672f8936434d1e4ce177bdb3ba1f8a431aa443f149b184fbcb7b9ad
bundles.py 5f5ef966a2f7c2fc0be0226558c89253a468f27caba796240fd9d9834dfb16d2
verify_borrow.py bf3bf074c15a990897e96f59f0aba11dbc4aca3e21ffdd5b9415799830d255a3
verify_bundles.py d334aecd72c8d5ae5a826da351b57eada7a0180081f391172f7c69c095cccafb
plane_test.py 4b0af4058507b82943d2471b396dfea0848fbb9e23195f206608a168171810ff
Concatenated bundle_verify1.log+bundle_verify2.log SHA-256 4faedaaebe2a539d2e1e62204b2ee2179f7f89b5c141a99b549e40035a43619e.
No Lean or official submission. Compact repository formula script is a standalone transcription, not claimed to have been rerun after publication. Full original code is in the chat archive.
