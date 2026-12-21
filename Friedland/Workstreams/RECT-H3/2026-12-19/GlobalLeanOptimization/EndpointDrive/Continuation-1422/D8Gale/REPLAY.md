# Fixed inputs and replay

The physical coordinates reuse D8GaleRawData1353. Pair and arm computations refer to the same 437 marks. Only mark375 physical rows are under this new arm test. A Nat shift-right lane extraction is parenthesized, masked, then reduced modulo 1009.

    python3 gen_gale_pair_row1422.py OVERLAY/gale-actual-reuse-cert.npz OVERLAY/gale-nested-chart-cert.npz D8GalePairRow01422.lean 0
    python3 gen_gale_arm1422.py OVERLAY/gale-actual-reuse-cert.npz 375 . X 0 2
    python3 gen_gale_arm1422.py OVERLAY/gale-actual-reuse-cert.npz 375 . X 2 4
    python3 gen_gale_arm1422.py OVERLAY/gale-actual-reuse-cert.npz 375 . X 6 4
    python3 gen_gale_arm1422.py OVERLAY/gale-actual-reuse-cert.npz 375 . X 10 2
    for i in 0 6 12 18 24 30; do python3 gen_gale_arm1422.py OVERLAY/gale-actual-reuse-cert.npz 375 . Y "$i" 6; done
    python3 gen_gale_arm1422.py OVERLAY/gale-actual-reuse-cert.npz 375 . Y 36 1
    python3 gen_gale_full_arm1422.py D8GaleArmFull3751422.lean

Use replay-1422.sh and the same pinned dependency overlay only for missing receipts. The actual pair inverse, actual arm normalized pivot products, and both reduced matrix ranks are distinct from the 49-by-57 physical arm coefficient table. Initial failed syntax trials are diagnostic only.

094b486810b10d94db109098e29d8443bda0f07397ef6cca0aa7ee96d807593a  gale-actual-reuse-cert.npz
5542f4f47b73a1a3bf36081918cdc5c18ac40f15474c6cf514a5e0998cdd6402  gale-nested-chart-cert.npz
