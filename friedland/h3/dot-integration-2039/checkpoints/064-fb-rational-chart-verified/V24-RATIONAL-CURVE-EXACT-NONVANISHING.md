# Algebraic first-order rational-chart nonvanishing for the original orbit bank

This is a precise mathematical lemma, independent of analysis/IFT. The Lean
source candidate `FBRationalCurveDensity.lean` is not yet strict-verified.
It does not establish the native common-dx bank or any current Box193 by itself.

Let K be an infinite field, I a finite (or arbitrary) index set, and S a set
of actual configurations in K^I. Suppose b∈K^I is a chart base and for every
slope s∈K^I there are univariate polynomials D,N_i with D(0) nonzero,
N_i(0)=D(0)s_i, and

    b_i + t*N_i(t)/D(t)   (i∈I)

belongs to S for all t with D(t) nonzero. Then no nonzero multivariate
polynomial q can vanish on all of S.

Proof: translate q by b, obtaining p(u)=q(b+u). Translation is invertible
and p is nonzero. Let m0 and M be the minimum/maximum total degree among
the finite support of p. Let p0 be the sum of all its degree-m0 monomials,
nonzero since at least one such coefficient is nonzero. Choose slope s
with p0(s) nonzero, possible over an infinite field. Write a generic
monomial exponent d, degree |d|, coefficient p_d. Consider the actual
univariate polynomial

    R(t) = sum_{d∈support p} p_d * t^(|d|−m0) * D(t)^(M−|d|)
                      * product_i N_i(t)^(d_i).

All exponents are nonnegative by the definitions of m0,M. At t=0 only the
minimum-degree terms remain. For each such term the product of N_i(0) powers
is D(0)^m0 times the corresponding product of s_i powers. Therefore

    R(0)=D(0)^M*p0(s) != 0.

For every t with D(t) nonzero, multiply the evaluation p(t*N/D) by D(t)^M.
Term-by-term the expression equals t^m0 R(t), since
|d|=m0+(|d|−m0) and M=|d|+(M−|d|). The polynomial t*D(t)*R(t) is nonzero,
so over an infinite field some t makes all three factors nonzero. At this t,
q(b+t*N/D)=p(t*N/D) is nonzero. This proves the lemma without claiming that
first-order vectors themselves are actual configurations.

## How to obtain the actual rational curves from V.4

- At the common true ordinary product tuple, choose an actual complementary
  coordinate frame to the independent radials s_i=x_i⊗y_i and fixed marks.
- Use the prescribed actual ordinary factor velocities: x_i(t)=x_i+t*u_i,
  y_i(t)=y_i+t*v_i. Their products are polynomial in t.
- Join these products (and fixed radial marks) to the fixed complementary
  basis to obtain an actual invertible frame M(t) with det M(0) nonzero.
- The annihilating quotient F(t) is zero on all moving radial columns and
  has prescribed first-order values on the fixed complement. In coordinates
  F(t)=H(t) adj(M(t))/det M(t), with polynomial numerator. The chosen
  velocities impose precisely the original ordinary equations, so the
  derivative at zero of this exact rational chart is the prescribed G.
- The broad record precomposition is T(t)=1+t B where B maps each
  exclusive record-cell basis vector into its own arm and fixes every
  shared cell. Its determinant at zero is 1. It preserves each arm for
  invertible t because it maps that arm into itself and is invertible.
- Include det T(t), det M(t), and all actual nonzero basis conditions in a
  common denominator D(t); multiplication by additional polynomial factors
  with nonzero value at zero is harmless. For a given record slope s,
  the rational record values have the same b at zero and slope s by the
  verified local interpolation and above actual quotient derivatives.
- If a coordinate value is R_i(t)/D(t), set P_i(t)=R_i(t)−b_i D(t).
  Since P_i(0)=0, t divides P_i(t) in K[t]. Hence P_i(t)=t N_i(t); the
  derivative at zero being s_i gives N_i(0)=s_i D(0), since differentiation
  of t N_i(t)/D(t) at zero has exactly that value. This is the curve
  hypothesis, with all charts defined and actual wherever D is nonzero.

For a simultaneous original raw open condition q_raw, use the full
multi-parameter rational chart of ordinary x,y, complement choice,
precomposition, and global factor GL(A)×GL(B) gauges. Every generic tuple
of independent marked x/y extends a fixed coordinate mark basis by GL;
therefore an arbitrary nonzero raw condition must not be restricted to
coordinate marks. The raw tuple variables admit unrestricted polynomial
regeneration on this open chart (ordinary x/y may move in all directions,
not restricted to original blocks away from the base). The actual quotient
basis and auxiliary free forms are varying chart coordinates as relevant.
The rational pullback of a nonzero q_record is nonzero by the curve lemma;
the rational pullback of the actual q_raw is nonzero by this unrestricted
raw parametrization. Their numerator product is nonzero in the polynomial
ring over K; multiply by all denominator factors, then choose one point
with nonzero evaluation. This makes all actual generic raw conditions and
the invariant orbit-record condition true at one actual parameter tuple.

The only downstream use permitted is a verified invariant obstruction
transport (marked arm U_i pull back by T^{-1}, shared cells fixed, target
planes preserved, forms contragredient), not a claim of arbitrary raw-record
nonvanishing without T.
