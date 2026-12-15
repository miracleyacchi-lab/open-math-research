# Replay

Use the committed versions of the sibling directories identified in DEPENDENCIES. Run with assertions enabled. Bash, C++17, Python 3, Node.js:
```sh
sha256sum -c SHA256SUMS
node core_fans.mjs > /tmp/h3-core-fans.log
cmp core_fans.log /tmp/h3-core-fans.log
node seam910.js > /tmp/h3-seam910.log
cmp seam910.log /tmp/h3-seam910.log
F=../first-gap-and-widthfree-third
python3 -B narrow.py "$F" nine.log ten.log > narrow.tsv 2> narrow.check
cmp narrow.log narrow.check
g++ -std=c++17 -O3 ../seven-eight-closure/quick.cpp -o narrow-quick
awk '$1==9 && $7=="rank" {print $1,$2,$6}' narrow.tsv | ./narrow-quick > nine.check
cmp nine.log nine.check
awk '$1==10 && $7=="rank" {print $1,$2,$6}' narrow.tsv | ./narrow-quick > ten.check
cmp ten.log ten.check
```
Node core checks are 76 fixed characteristic-zero-liftable auxiliary ranks. The other Node script selects proved integer gates. The C++ witnesses are actual projected tangent ranks at fixed (a,b,R) maxima. Projection supplies smaller c without changing R, and there is no cross-width extrapolation from that computation.
