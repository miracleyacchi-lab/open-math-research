# Double loss in the true quotient-star increments

On marks avoiding every nonzero bilinear form that is a difference
of two decomposables, a proper intermediate star sum A with all
fresh costs at least two admits a pair of fresh labels whose two
opposite crossing products are independent modulo A.

Proof in Lean: choose a functional F killing A and detecting some
crossing. Rank-one avoidance gives a label where both pure arms are
detected. Since its increment is at least two, a second functional G
kills A and one fixed first-arm witness but does not annihilate that
label's star. If all crossing determinants vanished, rank-two
avoidance would imply the polar identity at all x,y. Evaluating
first on one and then the other fixed pure witness forces G to
kill that star, a contradiction. The two independent crossings
force a drop of two by submodularity and permutation symmetry;
at cost one the ordinary strict drop suffices.

For any genuine maximal word on a strict triple with r>2(a+b), and
K≤a such that f(K)≥E, **actual_double35** gives s≤K with
2s≤w+1 and D=E−H≤s(w+1−s), where w=L−M. This is not itself
a final grid theorem.

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
and the modules in INPUT_SHA256 built on LEAN_PATH:
```sh
sha256sum -c SHA256SUMS
while read -r m; do lean -M3600 -j1 -DwarningAsError=true --root=. -o "$m.olean" "$m.lean" || exit; done < ORDER
```
