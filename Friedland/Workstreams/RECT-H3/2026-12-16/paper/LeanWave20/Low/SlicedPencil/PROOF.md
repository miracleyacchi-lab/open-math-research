# Odd-owner two-plane pencil construction (square first pair)

Fix an odd integer t=2s+1≥3, a=t+d, and c=2n. A genuine alternative to one-axis matching is obtained when nt≤r and t+a(a−t)≤r. The conclusion is GridSpan a a (2n) r.

Partition the third axis into n coordinate planes and give each plane t distinct owners. For one plane, specialize their first and second factors to the same t coordinate vectors and their third factors to pairwise independent pencil vectors z_i=(1,i). In every cell whose row and column both lie among the t marked indices, the local full tangents supply both pencil directions: two different owner directions if the indices differ, and the diagonal owner's two free third-arm directions if they agree.

For the d×d exterior square, use d² outside products e_i⊗e_j. The free third arms of those actual labels supply both coordinates in each chosen cell. For each exterior column, pair head rows (0,1),(2,3),…,(t−3,t−2). Each paired product (e_i+e_j)⊗e_k supplies a common pencil vector to two cells. Test this product along each of the two distinct pencil directions of the owner rows. Subtract the corresponding owner row direction to isolate the other cell. Thus both cells are full. For each exterior row do the transposed construction but pair columns (1,2),(3,4),…,(t−2,t−1).

The only unfilled cells are (t−1,t+i) and (t+i,0) for each i<d. The extra square product (e_{t−1}+e_{t+i})⊗(e_0+e_{t+i}) has these two cells plus an already full head-head and exterior-exterior cell. Subtract the latter two. Now the owner directions z_{t−1} and z_0 are independent, so exactly the same two-cell argument fills both remaining cells. Total outside labels: d²+2sd+d=a d. They are selected disjointly from that plane's own labels, but may be owners of another plane.

For simultaneous use of all planes, only first and second factors are chosen by the nonempty-open intersection of full-rank polynomial matrices. Each plane has its fixed disjoint owner labels and fixed pencil vectors. Its separate witness specializes all first/second pairs including its exterior ones; the intersection establishes a common choice, without assuming separate specializations agree. Every local column in the global span is an actual first-, second-, or third-arm derivative. The sum of all plane-supported subspaces is the full tensor space. The existing interpolation theorem places the witness on the official integer grid.

For r expected, the receiver inequality is a²≤r+t(a−1). At (13,13,14) the choices are (n,t,r)=(7,9,63).

A perfect strict short family is (a,a,c)=(15k,15k,20k+2), any positive odd k, with n=10k+1,t=9k and r=nt. Indeed a+a+c−2=50k and r(a+a+c−2)=a²c. The perfect rank r is not divisible by c or a: r mod c is n, and r/(15k)=3(10k+1)/5 is nonintegral. In a perfect format the single-axis matching capacity requires r exactly a multiple of its slice-axis size; thus it does not prove this family by any axis permutation. The two-plane rank argument does not depend on finite rank checks or assertions about arbitrary residual formats.

