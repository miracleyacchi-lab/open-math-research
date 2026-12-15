# Reproduction
Python 3 only, exact integers and fractions. Execute in the directory of these files:
  python gates.py 14 20
  python gates.py 6 13
  python direct.py
  python hetero.py
  python replay.py
  sha256sum -c SHA256SUMS
The first two commands generate t6.json,...,t20.json, deterministic but bulky (~35 MB total), not included because regenerable. The rest generate direct6.json,...,direct13.json and hetero6.json,hetero7.json. These are local witness/progression records. Reported counts from this run: 491,850 nonempty arithmetic classes (fixed t,a,d,n), 485,345 main, 6,049 direct, 40 heterogeneous; 416 bounded classes after all three gates (no unbounded class left), representing 450 previously covered short-c triples and nine new exact allocation triples. 42,104 unbounded classes admitted by the gates; arbitrary L within each is proved using affine endpoint/slope checks, not enumerated. Full routing replay 2,301 calls: 1,304 allshort, 471 exceptional, 275 long, 200 direct, 42 heterolong, nine exact. Replay includes representative actual dimensions and all nine final formats; it is a supplementary check, not the general proof. No new whole original tensor rank calculation or Lean verification. Earlier exploratory t4,5 runs were not part of the proof; their lines were excluded from the delivered scope logs. Initial replay had an over-restrictive assertion that C=2 needs u=0. G27's 3/4 exchange works also for u>=1 (no P); assertion corrected, then entire replay passed. No changes to covered class data.
