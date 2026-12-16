# Paired example: a construction fails in every orientation, but the tensor rank is proved

Take (a,b,c)=(12,14,40). The critical rank is 105, E=63, L=24, and σ=0. The frozen actual rank certificate is `12 14 40 63 2 22 84 1560` in twelve.log, authenticated by the BAND replay. Thus this is not a defect.

The earlier DONOR_LOSS identity at 6ca201c9358e479bda99f089e3dc1501e9db60e8 gives a separate negative statement about that algorithm. Permute the axes to (x,y,z), with y partitioned. Because σ=0, every block has zero loss, owner count n=rB/y and total deficit e=(xy−r)B/y. In this example y does not divide r in any orientation, so B is a multiple of y/gcd(y,r) and at least 2. A zero-owner cluster would have to be a singleton of weight B (the cluster cap for size≥2 is strictly less than sB). Vanishing row loss would give Bz=n, impossible since r<yz. Consequently all cluster deficits saturate e_i=B+s_i−2 and e−x=K(B−2) for some cluster count 1≤K≤x. At B=2 require e=x. For a single full block (B=y, M=0) the identical uniform-cluster argument of DONOR_LOSS §2 gives x∣r; it only needs r>z and r<yz, which hold in every orientation here.

The proper widths passing that necessary check are:

| (x,y,z) | allowed proper widths |
|---|---|
| (12,14,40) | 4, 8 |
| (14,12,40) | none |
| (14,40,12) | 16 |
| (40,14,12) | 12 |
| (12,40,14) | none |
| (40,12,14) | 8 |

No list sums to y with repetitions, and no first axis divides 105. Therefore the fixed-orientation internal donor proof architecture fails in all six orientations on a tensor format that has full actual tangent rank. This does not exclude mixed orientations within a decomposition, nor a coupled row-plane construction.
