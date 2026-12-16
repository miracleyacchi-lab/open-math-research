# Replays

Use Python 3 with assertions enabled, NumPy, Node.js and a C++17 compiler. The sibling directories are the ones pinned in DEPENDENCIES. This exact replay is not itself the proof of the unbounded cases.

```sh
sha256sum -c SHA256SUMS
python3 sixtyfive.py > sixtyfive.check
cmp sixtyfive.log sixtyfive.check
for n in marked_fan narrow_fans marked_atlas; do
  node "$n.mjs" > "$n.check"
  cmp "$n.log" "$n.check"
done
node near12.js > near12.check
cmp near12.log near12.check
python3 near12.py < near12.check > near12-py.check
cmp near12.py.log near12-py.check
OPENBLAS_NUM_THREADS=1 python3 extra8.py > extra8.check
cmp extra8.log extra8.check
F=../first-gap-and-widthfree-third
python3 -B twelve.py "$F" twelve.log > twelve.tsv 2> twelve-summary.check
cmp twelve-summary.log twelve-summary.check
python3 -B audit12.py "$F" > audit12.check
cmp audit12.log audit12.check
awk '$7=="rank" {print $1,$2,$6}' twelve.tsv > targets12.check
cmp targets12.txt targets12.check
g++ -std=c++17 -O3 ../seven-eight-closure/quick.cpp -o twelve-quick
./twelve-quick < targets12.check > twelve.check
cmp twelve.log twelve.check
```
