# Cluster transfer with arbitrarily many fractional destinations and growing ratio

**M.** The G67-V/S theorem yields the following long-third criterion. Use integers w≥3, s≥2 and
    A=(w+1)s ≤ B,   L=A+B−2,   L<C<(A−1)(B−1).
Suppose the actual critical E equals s(B+w−2). Define

    κ₀=(B+w−2)/(w+1),   k=ceil(κ₀),   r=(w+1)(k−κ₀),
    M₀=B−κ₀=wκ₀−w+2,   J=(w+1)M₀,    ell=C−J.

Here κ₀ is the mean quotient dimension, **not** the Gale ratio parameter. In particular 0≤r≤w. Define

    x(j) = j ell − (A−w−1) M₀.

Then H3 holds if ell≤0 or

    (w+1−r) max(0,x(k)) + r max(0,x(k−1)) ≤ J.                   (1)

In particular it holds without test (1) whenever κ₀>(w−2)(A−w). The latter conclusion permits any s≥2 for which the specified E occurs. For every w≥3 and 2≤s≤w+1, and every B with κ₀>(w−2)(A−w), it occurs at

    C₀=wL−(w−2)(w+1)−1.

The construction is for unbounded w,s and no upper bound on B or on B/A. No priority over all other H3 routes is claimed.

## Proof of the criterion

Use s clusters of w+1 sources, each with w+1−r low owners of size m=B−k and r high owners of size m+1. Their quotient dimensions are k and k−1. Each cluster has J labels and sum of quotient dimensions B+w−2. In total there are sJ=AB−E=R labels. Each source sends full to all w other members of its own cluster and nowhere else. At a source with quotient dimension K_h this costs

    f_h = B+w−2−K_h−w = M_h−2.

Thus every source has d_h=1. Own and full incoming labels are precisely the cluster's labels. The remaining third length is ell, with (s−1)J=(A−w−1)M₀ ordinary exterior labels, so the needed partial count at a target of dimension j is exactly max(0,x(j)) when ell>0. If ell≤0 the full rows suffice.

For ell>0 direct all partial assignments to the next cluster in cyclic order. Concatenate its required destination multiplicities and pad with waste to length J, possible by (1). Cut this list at the source sizes of the sending cluster. All choices are outside the diagonal and full sets. Since B≥(w+1)s and w≥3, k≥3. Moreover m−k≥(w−1)(k−2) and m≥w+2, by B=(w+1)k−w+2−r. Every target K≥2 and all source sizes are at least K+1. A list using a single nonwaste destination only, without waste, uses the ordinary G49A, G51 single tests with d=1 and M≥K+1. All-waste lists use no partial derivatives. Any other list without waste has length greater than the number w+1 of possible destinations, so a repeated color exists. For a list containing waste, if no color repeats then put the wasted label last as in G67-T. Equivalently, to use only the basic repeated-pair rule even in this case, observe that the only possible exception m=w+2 forces k=3 and r=w, hence B=w+5. Under B≥2(w+1) this forces w=3, B=A=8. Here κ₀=9/4, E=18, L=14, M₀=23/4, J=23. Since C≤floor(RL/E)=35, the only case with x(k−1)>0 is C=35, when x(k−1)=1 and x(k)=13. At C=35 the required count is 16, so distribute 13 copies of the first destination, three distinct singletons, and seven waste labels in that order among the sizes 5,6,6,6. Every list has a repeated color. For C≤34 at most one destination is positive. G67-V/S now gives the actual tangent and bounded integer-grid conclusions.

## A gate-free growing subregion

Write D=A−w. Then L=(w+1)κ₀+D, E=Aκ₀, R=AM₀ and

    RL/E = wL−(w−2)(w+1)−(w−2)D/κ₀.

If κ₀>(w−2)D the greatest possible C is C₀. At C₀, ell=wD−1. Every target has j≥κ₀−1, so

    x(j) ≥ (κ₀−1)(wD−1) − (D−1) M₀
         = (w−1)κ₀−(w−2)−2D+1
         > (w−3)(wD−1) ≥ 0.

The sum of the raw x over one cluster equals J−(RL−EC₀)/s, by substitution. Thus (1) holds at C₀ and also at every smaller C with the same E by monotonicity of positive parts. This proves the assertion even if one starts from a smaller admissible C.

For 2≤s≤w+1, the choice C₀ itself realizes this E. Indeed

    0 < RL−EC₀ = A(κ₀−(w−2)D) < (w+1)^2 κ₀ < L+C₀,

using D≥w+2. Also B>A follows from B−A=(w+1)κ₀−2w+2−D and κ₀>(w−2)D. We have C₀>L directly; E>L gives RL/E<AB−L and hence C₀<(A−1)(B−1). For the canonical layer n=s−1,

    E−nL = L−sD = (w+1)κ₀−(s−1)D > 0,
    f(s)−E = s(D−s+1)>0.

Thus the offset and the layer index can grow simultaneously. In this subfamily no terminal extension is needed since k is large. If r>0, A does not divide R, and B does not divide R since 0<s(w−2)<B and E=s(B+w−2). Neither simple divisibility criterion is required.
