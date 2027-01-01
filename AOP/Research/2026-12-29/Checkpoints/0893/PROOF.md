# Exact hyperplane/linear-section reduction of width-one marked receiver visibility

PAPER note. Identifies the actual geometric constrained tangent problem behind width-one small-small-room visibility. Gives exact equivalences for input and output spans, including the uniform ALL-λ requirement for Q=2. It does NOT prove generic linear-section nondefectivity or automatic visibility. The constrained variety need not be Segre and receiver marks can be singular on it. No Lean/H3 change.

## 1. True linear section of the core, not a guessed independent subspace

Use the actual fixed-format common-core model: W ambient P of a core Segre Y, r true distinct generic labeled pure core marks p_l spanning S dim r, ̅W=W/S dim H=P−r. Assume U_l=(T_aff,p_l Y+S)/S dim G (for example H≥G gives this actual common generic property by independent pure radial additions). Receiver width ONE with owner set I_R size k, receiver true map injective, so
    Z_R=Σ_(i∈I_R) U_i ⊂ Wbar, dim Z_R=kG,
    Q=Wbar/Z_R, q0=dim Q=H−kG>0.
Here Z_R is also exactly the "invisible core subspace" from CP0806 because the receiver physical width is one. The RAW actual subspace in W representing it is
    L=S+Σ_(i∈I_R) T_aff,p_i Y, dim L=P−q0.
Let F_1,...,F_(q0) be a basis of its linear annihilator L^⊥; these are actual global linear forms in the specified core tensor coordinates. Define the projective LINEAR SECTION
    Y_L=Y∩P(L).
All r actual core labels lie on this section, because S⊂L. Receiver ordinary labels satisfy all defining forms and have their WHOLE true core tangent in L, so can be singular on the section; no generic smooth section theorem automatically applies to these actual marks. We need only the donor labels.

Suppose for each donor l the true AUGMENTED width-one marked receiver map, adding l as one more ordinary owner at the SAME actual core label with same S, is onto Wbar, i.e.
    Z_R+U_l=Wbar.
This follows, for example, if q0≤G and the ordinary-core rank at k+1 own marks (plus remaining r−k−1 independently varying true pure radials) gives full marked width-one rank as in MarkedWidthOne-BilateralVisibility. It is an actual rank premise, and can hold simultaneously for all l via common generic opens. Then the differential at the donor pure point p_l of the q0 defining linear forms has rank q0: F_α annihilate S and their value on the actual affine tangent factors through U_l, and the quotient onto Wbar/Z_R equals ̅W/Z_R. Radial x_l already maps zero, so the same rank on projective tangent. The implicit function/regular local Jacobian criterion on smooth Segre Y proves the ACTUAL section Y_L is smooth of codimension q0 in Y AT EACH donor p_l. This is a local geometric statement, not a claim the entire special section smooth or irreducible.

Its true affine tangent at p_l is exactly T_aff,p_l Y∩L (all actual defining form derivatives are their linear restrictions). Since S⊂L,
    U'_l=(T_aff,p_l Y_L + S)/S
        =(T_aff,p_l Y ∩ L + S)/S = U_l ∩ Z_R.
Second equality of quotient intersections follows directly: a class represented by an actual tangent vector x lies in L/S iff x∈L because S⊂L. And dim U'_l=G−q0 by the genuine onto differential rank. Thus the previously abstract "invisible component tangent" is literally the reduced tangent of a true linear section, not a freely chosen dimension-(G−q0) subspace.

This section may be very special (it contains receiver tangents and all pure marks). It is not the original Segre, and ordinary or marked rank-max theorems for a binary/ternary Segre cannot simply be applied to it. Those known actual evaluators can certify the enlarged receiver premises, but not the following restricted donor rank automatically.

## 2. Exact constrained marked donor kernel and input visibility

Let donor physical width v, donor owners I_D (size s_D), genuine donor map J_D:⊕_(l∈I_D)U_l→C_D⊗Wbar onto, K its true kernel dimension κ=s_D G−vH. Its true physically invisible common kernel in the prior dispatcher is
    K_invis=K∩⊕_(donor l)(U_l∩Z_R).
Define the restriction
    J_D^L:⊕_(l∈I_D) U'_l → C_D⊗Z_R,
      (z_l)↦Σ_l a_l⊗z_l,
with the SAME actual donor split marks a_l, nonzero. This is a true marked core-section quotient map: actual smooth section donor tangent directions reduced modulo S in the core section ambient L/S, all other radial labels retained. Receiver labels may be singular on the section but only their pure radials are retained in the donor model. No independent arbitrary subspaces. By the exact identity above its kernel equals K_invis, not just inclusion.

Hence the exact input visibility span dimension of the actual physical L_phys is
    dim row_span = κ−dim ker J_D^L
                 = κ−s_D(G−q0)+rank J_D^L.
If J_D^L happens to be injective, all input directions visible. Injection is arithmetically possible iff
    s_D(G−q0)≤v(H−q0), equivalently κ≤q0(s_D−v),
but this true constrained marked rank is a NEW geometric problem, not supplied by the inequality. If its actual kernel has dim<κ and q0=1, some physical transfer is nonzero, giving rank1 repair at upper side with q0=1, or more generally at min needed1. If κ=2 and one wants lower rank2, injection of this true constrained map gives full row visibility; separate output span≥2 still needed. If κ>2 and need2, dim ker≤κ−2 suffices for row span≥2. These exact relations reduce the previously opaque "intersection/visibility" to a concrete special linear-section tangent rank problem.

## 3. Uniform EVERY-λ output visibility, not a few samples

For width-one receiver the actual projected family Φ_w:K→Q is scalar-weighted sum of donor components (receiver mark displacement vector in a one-dimensional factor). A true nonzero λ∈Q* annihilates every physical output iff λ(P_l z)=0 for ALL l and z∈K (independent owner scalars). Equivalently
    K ⊂ ⊕_(donor l)(U_l∩ker λ).
Lift λ to the corresponding raw nonzero linear form in L^⊥. Define its TRUE core hyperplane section Y_λ⊂Y. Since the defining forms of L have derivative rank q0 jointly at each donor label by §1, EVERY nonzero λ derivative is nonzero there. Hence at every donor, this true hyperplane section is smooth locally codim1 and
    U_l^λ=(T_aff,p_l Y_λ+S)/S = U_l∩ker λ,
    dim U_l^λ=G−1.
Define the actual restricted donor marked map J_D^λ:⊕ U_l^λ→C_D⊗ker λ using the SAME donor split marks and same S. Its kernel is a genuine subspace of K, and λ in A_out (actual output annihilator) iff ker J_D^λ=K, equivalently dim ker J_D^λ=κ. Thus full output visibility q0 means
    FOR EVERY nonzero projective λ∈P(Q*), dim ker J_D^λ < κ.
In particular q0=2: if this uniform statement holds then output span=2, giving exact j=2 output condition. The dimensions are actual restricted section tangent ranks, not assumed max. If J_D^λ is independent for all λ, the uniform condition follows provided κ>0, but such a theorem is NOT supplied here.

For precision about genericity in this **universal λ** assertion: restrict core and actual donor/receiver parameters to a nonempty common irreducible rank-open chart where the displayed local actual ranks, common S, and all augmented derivative ranks are exact, and choose rational bases for the corresponding vector bundles. Over its projective bundle P(Q*) the U_l^λ have constant rank G−1, since every λ nonzero derivative by joint surjectivity. Hence the bad incidence dim ker J_D^λ≥κ is a CLOSED determinantal condition there (rank bound on actual bundle map), equivalently failure of desired strict inequality since ker⊂K. Projection to the base is closed because the projective bundle has proper projective fibers. Therefore to prove generic uniform absence of λ-bad one may exhibit ONE actual fixed core/mark tuple with no bad λ, yielding nonempty open after this projective argument. Alternatively directly compute the actual linear output span from physical owner maps. Checking a few λ sections at unrelated or even same generic tuples does NOT prove uniform full output, unless an additional valid polynomial/Grassmann argument excludes all bad λ. This handles the exact Q=2 issue; no unjustified intersection of uncountably many opens.

Both row and output conditions remain separate. For j=2 the prior exact rank-one-linear-space classification makes them sufficient for some actual rank2 transfer once truly proved; for higher j they are not generally sufficient. The geometric task remaining is precisely the actual marked tangent rank of these constrained linear/hyperplane sections. No theorem here that generic hyperplane sections preserve arbitrary marked nondefectivity, especially with receiver marks singular and shared radial label geometry. No finite numerical claim or core section rank witness included.
