# An exact extension for three seven-row progressions

**C.** At $a=7$, all the following strict triples have the full genuine tangent rank at the critical number of labels:
* $c=b+8$, even $78\le b\le130$;
* $c=b+9$, odd $79\le b\le91$;
* $c=b+10$, $b=78,80$.

These are respectively $c-L=3,4,5$, since $L=b+5$. The extra.py generator constructs the 36 triples and takes the largest listed $c$ in each fixed $(a,b,E)$ class. In these progressions all classes are distinct, so every listed triple is directly certified without interpolation between different widths.

Use BAND.md §§1–3 unchanged. In a scratch directory increase only the format guard of quick.cpp from $b\le100$ to $b\le130$; the same prime and arithmetic cap apply. With assertions enabled the complete replay is:

~~~sh
python3 -B extra.py > extra.txt
sed 's/b>100 || a\*b>CAP/b>130 || a*b>CAP/' quick.cpp > ext.cpp
g++ -std=c++17 -O3 -march=native ext.cpp -o ext
./ext < extra.txt > extra.check
cmp extra.log extra.check
~~~

All 36 certificates passed, with 937,764 total compressed columns, largest temporary dimension 691 and respective counts 27, 2, 7 for seeds 1, 2, 3. The single-core elapsed time was 61.753 seconds (machine dependent). The seed and window conventions, terminal injectivity proof, characteristic-zero lift and bounded integer witness are exactly those of BAND.md. No unrestricted inference from these 36 ranks is made.

