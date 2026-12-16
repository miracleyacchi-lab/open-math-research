# Harmonic transport with paired labels

Write q=m/l and v=m%l, both in natural arithmetic. The shift by v is a permutation S on the l coordinates, even for v=0 or gcd(v,l)>1. If each coordinate of Y or of (2I−S)Y vanishes, a maximum of |Y| shows Y=0. Hence 2I−S has an inverse, and testing its inverse rows on the tail of a tail-supported vector detects that vector, with no general-position assumption.

The l distinct lth roots of unity give injective harmonic readout of a row, with the cyclic shift read as multiplication by u^v. The two endpoint lemmas implement the short- and long-window transport laws in these coordinates. The last v rows of the inverse change of coordinates read on T are used in both cases. The resulting support recurrences concatenate along the actual integer cuts; the final free tail has size δ. The theorem endpoints requires a separate zero-test on precisely that tail.

Finally design fixes one reindexing of m tests, with δ designated disjoint pairs at equal slope. The regular members are put in the correct last δ positions in reversed order. For q=1 use the tail test rows; for q≥2 use ordinary coordinate rows. These choices involve no perturbation yet. The conversion from literal polynomial samples to the two harmonic hypotheses, and then to all coefficients, is a separate step.
