# Closing the unpaired tail of the symmetric chart

Use m>0, b=(m+2)n+(m+1), m≤2n. The base packet SymmetricEven28
covers smaller remainders. Here there are exactly m+1 extra ordinary
labels indexed by Option(Fin m), the m "some" labels reserved as the
opposite radial pivots of their respective colours; "none" has colour 0.

Each bucket still has n ordinary receivers. Give an additional physical
tail label to each dependent bucket (its own "some" label), give the
"none" tail to ordinary bucket 0, and give the **genuine dependent label**
of colour 0 to ordinary bucket 1. All tags, including tags on unused
dependent labels, are assigned globally and both third frames are
constructed explicitly.

For the local witness in any one bucket use its extra ordinary sender,
or the "none" sender for the dependent-label test. This one row is the
unit vector of the "none" tail coordinate and has voice zero. All other
extra ordinary rows vanish. The old receiver rows restrict to the old
chart; their divided differences are unchanged because every added
voice, the negative-label voice and each current receiver voice are zero.
The opposite ordinary radial equations first determine f in terms of h,
so the old tests kill all old h entries. The extra physical row then reads
h(none), or the dependent arm reads −h(none) since its other terms are
now zero. The reserved radial rows finish the argument.

The augmented matrix has a single additional polynomial row for this
actual test. Its injectivity is proved equivalent to the stated local
equations, so the open-intersection step remains valid in both directions.
SymAugZero28 derives the extra equation from the genuine arm at its
marked label; SymAugGrid28 performs the two-plane deformation via
SymFamily28, and applies integer-grid transport. The result is an exact
grid theorem for **every remainder** at the indicated critical rank.
