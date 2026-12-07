# Reproduce
Python 3.10+, C++17. From this directory:
```sh
python -u scan.py
python -c 'import json;print("\n".join(f"{a} {m}" for a,m,r in json.load(open("uncovered.json"))))' > cases.txt
g++ -O3 -std=c++17 literal.cpp -o literal
./literal < cases.txt > literal.log
./literal < small_cases2.txt > small_literal2.log
python -u independent.py
```
Expected 90343 anchors: 1427 pure, 498 shared, 88405 independent, 13 uncovered before literal witnesses. Exact final scan output totals: TOTAL {'uncovered': 13, 'independent': 88405, 'pure': 1427, 'shared': 498} seconds 27.535.
Independent output saved verbatim in independent.log. Earlier insufficient quota menu left 116. GF2 failures followed by GF3 successes are not complex rank obstructions. Full raw scan and literal logs, initial menu, complete proof and SHA256 manifest are in local archive; the repository has condensed proof and runnable scripts. No binaries. Lean arithmetic candidate only, use repository pinned toolchain and root build/kernel/axiom audit.
