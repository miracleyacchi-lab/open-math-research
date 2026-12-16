# Simultaneous opposed systems without changing any nodes

Fix distinct t, sample rows z and exponent u. For a b-coordinate middle
family y and its opposite Y, let f_r,g_r be pairs of forms on the middle
space, one per quotient slot r, and write f(z_i)=sum_r z_ir f_r.
Bilateral(t,z,u,y,Y) says the following linear homogeneous system
has only the zero solution, including the auxiliary forms A_i:

    f_r(Y_j)+t_j g_r(Y_j)=0,
    f(z_i)(y_i)=g(z_i)(y_i)=0,
    diff_u(t_j,t_i) f(z_i)(y_j) = A_i(y_j).

The diagonal value of diff_u comes from the completed geometric sum.
Introducing A_i removes the need to keep a null-space basis for varying y.

By OppositeRadials28 we can choose y spanning and Y such that all first
equations express (f_r,g_r) exactly by the common projected columns Q.
The second equations are then the ordinary direct tests. Taking the known
linear relations of y in the third equations recovers the marker tests:
the right sides vanish, independently of A_i. By joint injectivity all
projected variables are zero, and spanning y now forces A=0.

The matrix F of these equations is linear in (y,Y). Let G be the matrix
obtained by reversing the middle families. Injectivity of F yields a
left inverse h. Put D=hG. There is a single scalar e for which both
I+eD and D+eI are injective: these are nonempty principal-open tests,
the first nonempty at 0 and the second at 1/w where w is any nonzero
good scalar for the first. Thus F+eG and G+eF are simultaneously
injective. These are exactly the two systems for the actual common
pair y+eY,Y+ey, in opposite orders. Since m>0, the auxiliary-only
test also implies that each middle family separates all middle forms.

The scope is 0<l≤m, m=b+D, b=k+D, 0<D, m<kl≤(D+2)m. No extra
generic-position, independence, or parity assumption is used here.
The bridge to all genuine tensor arms is a subsequent step.
