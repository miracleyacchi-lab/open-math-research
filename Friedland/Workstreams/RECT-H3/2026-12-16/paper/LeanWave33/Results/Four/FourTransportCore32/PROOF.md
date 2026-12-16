# Exact chain propagation for paired endpoint supports

Take any coefficient type with a predicate Z interpreted as vanishing.
Vectors X_j are indexed by Fin l. The statement Tail(s,X) requires Z on
all indices i with i+s<l. Write S(i)=i+v modulo l with v<l. No assumption
on gcd(v,l) is made. The proof explicitly produces a preimage under S.

Consider a chain of n consecutive bins. At a cut let s,t be the incoming
and outgoing tail lengths; the local cases are precisely:

* Narrow: v<s, width q+1, t+v=s. Require Z(X_i) on the last v coordinates
  and the equivalence Z(Y_{S(i)}) iff Z(X_i) at every i.
* Wide: s≤v, width q+2, t+v=s+l. Require this same equivalence only on
  the last v coordinates.

For a required outgoing zero take a preimage i. In the narrow case a
wrapped preimage is killed directly and an unwrapped preimage is in
the incoming zero set. In the wide case the outgoing test rules out an
unwrapped preimage and a wrapped preimage lies in the incoming zero set.
This proves Tail(t,Y). Conversely if Y vanishes identically, X does too:
all indices are controlled in the narrow case; in the wide case every
unwrapped index is already forced by s≤v. Equality s=v is included.

Start with s₀=l, so no initial zero is assumed. Propagation and backward
implication together show that any terminal test killing vectors with
the final support bound kills every endpoint. The coefficient type and
predicate are arbitrary, so one may take complex coefficients and Z(x)
to mean x=0. The arithmetic values in PairCarry30 give the intended cuts.
The local implications still have to be produced by the actual sampled
polynomials; the present theorem does not assume that step is automatic.
