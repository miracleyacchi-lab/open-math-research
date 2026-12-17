# Reproduce the row 2 support

In this directory check `sha256sum -c SHA256SUMS`. Use a local checkout containing the named frozen commits:
```sh
python3 scope.py /path/to/research-checkout > scope.actual
diff -u scope.log scope.actual
g++ -std=c++17 -O3 -march=native quick.cpp -o quick
cat active-extra.log active-ten-flank.log | awk '{print $1,$2,$3}' | ./quick > live5.actual
diff -u live5.log live5.actual
```
`quick.cpp` is byte-identical to `seven-eight-closure/quick.cpp` at b505b832; no width guard change is needed for these five requested rows. The two requests at a=7 have widths 78 and 80 and the three a=10 requests have widths 65, 67 and 68. The exact run checked 97,960 compressed columns in total. `scope.py` is an index/coverage audit, not an executable replacement for the modular certificate proofs.
