# Square H2 — audited exact-resume ledger (2026-12-16 01:15 JST)

Prior [00:50 checkpoint ledger](square_recovery_20261216_0050JST.md).

**37/61 retained cases kernel accepted (25/40 small, 12/21 high); 7 partial, 17 without a completed fresh-case receipt.** New accepted cases 13_36, 13_41, 18_28, 20_20; 641 numerical proof modules previously validated. Final original H2 endpoint not yet checked; official LTS acceptance separate.

Downloaded all eight newly available completed delta ZIPs and matched each digest against GitHub Actions SHA256. Independently audited 162 fresh module records, source/object/log/audit/resource bytes and exact dependencies. Existing active jobs without receipts are not counted.

| Case | Fresh | Reused | Verified closure | Remaining | Case kernel accepted | Artifact | Max fresh RSS GiB |
|---|---:|---:|---:|---:|---|---|---:|
| 13_36 | 49 | 142 | 191/191 | 0 | True | [16902273316](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568859209/artifacts/16902273316) | 7.955 |
| 13_41 | 48 | 142 | 190/190 | 0 | True | [16901943573](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581080725/artifacts/16901943573) | 8.431 |
| 18_28 | 5 | 202 | 207/207 | 0 | True | [16899948071](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581050600/artifacts/16899948071) | 11.542 |
| 20_20 | 4 | 218 | 222/222 | 0 | True | [16901601512](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581045053/artifacts/16901601512) | 13.730 |
| 21_26 | 11 | 182 | 193/216 | 23 | False | [16901225720](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568843603/artifacts/16901225720) | 8.586 |
| 22_26 | 0 | 180 | 180/274 | 94 | False | [16900900917](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581072478/artifacts/16900900917) | 0.000 |
| 23_23 | 5 | 595 | 600/646 | 46 | False | [16901810734](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581060482/artifacts/16901810734) | 7.024 |
| 23_26 | 40 | 143 | 183/242 | 59 | False | [16901325571](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568859209/artifacts/16901325571) | 7.608 |

Archive SHA256:

- 13_36: `707d67726398b5c13f6499e12cbf34a926c84ea673af4bdd4fa16c7ba9959823`
- 13_41: `8884e80b981d346fc674f19ad791bf909fd2c416b88f5c36c42f7d85ab67a23e`
- 18_28: `46dde939539fe02cd568cde6966b270fb47bd60d88b2a574e6fb04986bf96654`
- 20_20: `7a561f3838f2b76983222b28356c9f419c95833c7af86fd0570476052c5d4068`
- 21_26: `957ac9521e34dc9ba710e6be1d7650286f3f7cb644e7cb54739dd72fea675e44`
- 22_26: `19d130d70658586b754ee5b8ed058dcf524acb6242a077ce3cf0e59cd9a0b431`
- 23_23: `a80a3e94d5891b5010c22146564997806c23fd0dc1511ce055f6248831989d1e`
- 23_26: `0817651d701d5533d51cd184ca98ac117f5f36072ba0ccf8a03e21d13e8f4d6c`

## Failure diagnosis and source-pinned recoveries

- 22_26: prior interval adapter generated a definition using unqualified digit and B without opening Friedland.Word/Plane. Lean exit 1 with both unknownIdentifier diagnostics; kernel journal no OOM. Fixed only failed OOMRange0 by inserting the exact namespace opening already verified in 23_23 layout. All 180 accepted source/object records preserved.
- 21_26 and 23_23: Lean -9 at 37.575s and 35.873s respectively in the unaccepted blocks SeedGroup3Part2_2 and SeedGroup6Part2_2, containing the same whole-domain labels equality as the confirmed earlier 21_23 OOM. No journal data on these particular runs, hence OOM suspected only. Pointwise FinIntervals proof on 959 and 1044 indices with 16-row maximum, gluing by funext. Preserve other declarations including original block name and body of matchPivotRow/successor intervals.
- 23_26: Lean -9 at 41.564s in SeedGroup0Part1_3, layout and first weight interval 19. No journal proof of OOM. Apply same verified-layout namespace opening and original masksAgree predicate on intervals of <=32, first weight range split <=4. Exact original theorem statements preserved.
- New [adapter v2](https://github.com/miracleyacchi-lab/open-math-research/commit/2df897b7f1bd5aac0306cfe5ae34645ad0c8b19e) pins each failed source SHA256; no accepted module imports any of these failed targets. Original 23_23 micro/interval generator fetched and matched exactly (blob a47abca70bae3315f1c4bcf0a2e08c92330655c7). Static tests used the actual archived failed source and verified no collision or change to other generated files, exact index partition, adapter Python compile/injection. The new generated Lean proof bodies have not yet been checked. Expected closure sizes: 21_26 278 (193 preserved); 23_23 714 (600 preserved); 23_26 289 (183 preserved); 22_26 274 (180 preserved). These larger module counts are finer verification units, not loss of prior acceptance. 9 GiB scope and 1500s research run window unchanged; added kernel journal capture to new recovery workflows.

## New workflows

- [22_26 namespace repair](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586546089) — commit 017e2f2052618dc68292f25f6cf4845631f4e60e.
- [23_23 label interval recovery](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586552601) — commit 40ebabefb750becf3b6a5df4954536797d4d7572.
- [21_26 label interval recovery](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586557993) — commit db1a2c9bd183b3a73eb831592850560244ee9ad8.
- [23_26 layout/weight recovery](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586564388) — commit db70e317cf75270cab967bc91f135ddd1ba54cb9.
- [13_48, 11_60, 9_70, 13_66, 12_70](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586570749) — commit 5fe600ed0bd01709f4c5a4052f3ad58f5e5b81e4.

Five new workflows and nine matrix jobs observed in progress or queued; YAML/bash and simulated artifact receipt/argument checks passed. Earlier jobs 21_23, 22_25, 23_24, 17_35, 11_45, 12_45, 12_46, 20_34 still in progress/queued at last observation. Seventeen outstanding cases assigned, seven unassigned. No duplicate case queued; no accepted source edits. LTS PRs 227367, 294544, 296080 all open and unchanged.
