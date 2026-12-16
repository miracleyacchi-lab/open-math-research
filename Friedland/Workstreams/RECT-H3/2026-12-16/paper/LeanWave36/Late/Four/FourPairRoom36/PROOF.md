# Realizing the compressed two-sheet test

Fix n=k+2+2s, c=n+ℓ and a finite middle index set P of size k+1+s.
Split the third coordinates by any bijection Fin n ⊕ Fin ℓ ≃ Fin c.
The first n basis vectors form the opposite third labels. The remaining
coordinates support z, with the exact map push implementing extension by
zero. Take an injective slope list T of length n.

If the radial equations have presentation Q for W, restrict a conormal
pair U,V to each complementary coordinate. The presentation gives one
k-vector of coefficients on that coordinate, **shared by both sheets**.
Combining these vectors into x on Fin k × Fin ℓ yields projected, with
both restrictions equal to pairSheet Q x. The assertion is proved by
basis expansion on both sides, not by a dimension count.

The equation compressed x=0 is equivalent to the restricted hit,
collision and missing-row tests. Thus injectivity RoomH forces x=0.
The other n coordinates vanish because Total W kills a linear functional
zero on all W labels. Hence U=V=0 on every coordinate. This proves
honestH for an actual presentation; it does not require the initial
free projection itself to be realizable.

For fixed x each sheet depends linearly on the free coordinates of Q.
The nonempty coefficient minor condition free_room intersects the radial
lock and pivot conditions on this very same parameter space. At that
point the old radial realization theorem gives the desired presentation,
and the lock itself gives Total W by testing the first sheet at zero.
The resulting existential DetectH is room_lift. In particular the
implication uses no extra generic-position hypothesis on the supplied
witness Q.
