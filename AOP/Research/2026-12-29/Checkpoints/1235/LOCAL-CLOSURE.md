# Exact actual local pair catalogue supplement: all protected row types

2027-01-01. Removes the additional local-type assumption in PROOF.md (not the separate integer roster or routing assumptions). Same notation and construction as empty-pair proof SHA 0690be83bec55e948daa05f4981a2f3f45b764b594022ce9f347e20bce697e8a. Row types are empty CC/BC or incoming AC/AB, where A denotes the genuine axis1 incoming fiber and B/C denote genuine exclusive fibers on axes2/3 respectively. All 16 ordered type combinations admit the SAME three actual shared pure radials and a single true typeC two-column crossing. No numerical rank sweep.

Write p_ij=x_i y_j and F1=p00*z0+p11*z1, F2=p01*z0+p10*z1 for the two row normals. Radials are actual (1,t)⊗(1,eps)⊗(-eps*t,1), for (t,eps)=(1,1),(2,1),(1,-1); all annihilated by both F_i. For empty row CC/BC use the actual coordinate fibers and rank7 argument of the preceding empty-pair proof.

For the four incoming row cases choose the following actual coordinate fibers:

Row1 AC: A⊗e0⊗e1 and e0⊗e1⊗C.
Row1 AB: A⊗e0⊗e1 and e1⊗B⊗e0.
Row2 AC: A⊗e0⊗e0 and e1⊗e1⊗C.
Row2 AB: A⊗e0⊗e0 and e0⊗B⊗e1.

All are true fiber subspaces of W=A⊗B⊗C. The two listed fibers in each row have disjoint coordinate supports and are annihilated by that row's F_i. Thus they span 4 dimensions. In that row choose three coordinate tests vanishing on both fibers and evaluate the same three radials in the indicated order:

  Row1 AC: (p00*z0,p10*z0,p11*z0):
      (-1,-1,-1),(-2,-4,-4),(1,1,-1), determinant -4.
  Row1 AB: (p00*z0,p01*z0,p01*z1):
      (-1,-1,1),(-2,-2,1),(1,-1,-1), determinant 2.
  Row2 AC: (p00*z1,p01*z0,p01*z1):
      (1,-1,1),(1,-2,1),(1,-1,-1), determinant 2.
  Row2 AB: (p01*z0,p11*z0,p11*z1):
      (-1,-1,1),(-2,-4,2),(-1,-1,-1), determinant -4.

Hence in every row type the actual incoming/individual fibers and three shared radials have rank7, with normal F_i. Actual crossing core p=(1,2)⊗(1,3) and actual last-vector sum of the two row labels creates the two columns [p⊗e_i;p⊗e_i] with normal quotient matrix [[1,6],[3,2]], determinant -16. This fills both rows for all ordered combinations, including both incoming C orientations and incoming C/empty.

This eliminates the Type note qualification in general protected-row PROOF.md section2. Every protected row or broken pair routing local type in that proof now has a genuine coordinate/pure-parameter specialization. The local rank-open intersections still rely on same unrestricted auxiliary actual labels as that theorem, not independent fake normal positions. The theorem remains conditional on its exact symbolic integer roster/transport bounds and all-lines sign requirement; arbitrary critical balanced formats/line transfer not inferred.
