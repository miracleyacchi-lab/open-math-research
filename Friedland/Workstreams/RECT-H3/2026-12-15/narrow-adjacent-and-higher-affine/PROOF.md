# Narrow adjacent layer and higher signed strips

The common notation is \(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ d=E-L\) in strict rectangular H3.

1. [Narrow adjacent layer](NARROW_ADJACENT.md). Set \(n=a-2,\ N=b-1,\ \mu=2c-r-n^2,\ t=2\mu-n\), with \(t\) not the canonical budget index. For \(a\ge5,\ b\ge3a-8,\ E=2b-1\), the actual critical tangent span is full for **all** admissible \(c\). There is no \(c\) residue or width proportional to \(a^2\). Without this \(b\) gate the paper proves the stated \(\mu\) and mixed-\(t\) subregions. It uses [the multiple-broadcast proof](MULTIPLE_BROADCAST.md) and [the wide mixed remainder](MIXED_REMAINDER.md), followed by a separate diagonal-slope evaluation of the projected tall conormal. No extrapolation from finite ranks is used.
2. [Higher affine channels](HIGHER_AFFINE.md). At \(k\ge2,\ a\ge4k+8,\ 1-k\le\eta\le a-2k-4,\ d=k(b-1)-\eta,\ g=a-2k-3-\eta\), the width \(b\ge100a^2\max(1,k/g)\) suffices for every \(c\). In particular it is quadratic in \(a\) independently of \(k\) whenever \(g\ge k\). The proof explicitly chooses genuine noncolliding nodes before its transfer incidence.

The exact small grid follows from the pinned bridge. The unrestricted noncontained problem is not solved.
