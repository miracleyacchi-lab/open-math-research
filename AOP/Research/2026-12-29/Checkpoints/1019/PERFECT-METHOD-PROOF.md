# Exact perfect strict-balanced scope of the cap-free direct sign roster method

2027-01-01 JST. Pure arithmetic classification of the actual sufficient direct sign certificates of preceding no-cap theorem SHAd78555369afe34851d9ae566ca8f90dc228022c0e1a9f024f377f29c9ce86848 (mathematical peer audit pending at writing). This is NOT a necessary condition for true tensor rank, and NOT a new tensor defect claim. It gives an exact method obstruction to guide mixed-sign repairs, without huge roster searches.

Let actual three vector dimensions (P,d,e)≥2 (not assumed ordered). Write z=max and x,y the other dims. Assume strict balanced z<(x−1)(y−1). Let S=P+d+e−2 and r=Pde/S an INTEGER. Then xy>S and hence r>z≥P,d,e.

For this fixed selection of base W width P, D width d and E width e, the following are equivalent:

(1) Some binary d×e roster of r ordinary marks has direct sign gaps all nonnegative, or all nonpositive.

(2) There is an integer c, 2≤c≤min(P,d−1), such that
       c²−(d+P−1)c+dP−r=0,
       c divides r and d divides r,
       F=r/c, H=e−F≥1, R=r/d,
       H(P−R)=R(c−1).
   Here at most one c passes the interval gate.

Proof. The sum of signed D/E gaps equals N−rS=0. Common sign forces every individual gap zero. In particular all nonnegative so the cap-forcing argument applies: any active nonfull col degree≤P. No full column C=d is possible because its D gap would be d−r<0. Thus active degrees belong to [1,min(P,d−1)]. Their common polynomial f(c)=(d−c)(P−c)+c−r vanishes. It is strictly decreasing on this integer interval: for consecutive c,c+1 there, c≤P−1 and c≤d−2, so f(c+1)−f(c)=2c−d−P+2≤−1. Therefore all active cols have same c.

If c=1 and H=0, r=e contrary to strict balanced. If c=1 and H>0, E_i=H(P−R_i)=0 forces every R_i=P, so r=dP, contrary to r=dPe/S<dP since P+d−2>0. Thus c≥2. Then H=0 would force (c−1)R_i=0 for every row, impossible since r>0. So H>0. Equations E_i=HP−(H+c−1)R_i=0 force all row degrees same positive integer R=r/d. Number of active columns F=r/c. This proves (2).

Conversely under (2), choose F active cols each degree c; each successive col gets the next c consecutive slots of the cyclic list of d rows, with no repeated row within a col because c≤d. Total slots Fc=r=dR, so all rows exactly R. Other H cols inactive. All D gaps zero by quadratic, E zero by equation. Thus (1) follows. Under the accepted actual no-cap geometry, any such roster proves actual perfect rank, and deletion/append every ordinary rank. No other tensor shape claim from absence of roster.

Alternative Diophantine parameterization: set q=P−R−c. Then the D and E equations become
    q(d−c)=c(R−1), H(q+c)=R(c−1).
Here R≥2 and q≥1: R=1 gives q=0, then Hc=c−1 impossible. Hence one may generate from c≥2,q≥1,R≥2, subject to integers
    P=R+c+q, d=c+c(R−1)/q,
    F=dR/c, H=R(c−1)/(c+q), e=F+H,
retaining P,d,e≥2 and strict balanced. Conversely these integer equations and d>c give perfect common zero signs via cyclic roster, so impose true perfectness (gap identity). This classifier does not enumerate any roster.

Exact fixed-dimensional decision: compute r and use integer quadratic discriminant (d+P−1)^2−4(dP−r), testing at most two exact roots with all divisions and conditions (2). For unordered shape, test at most six actual assignments of its three physical dimensions. No physical rank recomputation.

Illustrative rigorous **obstruction to this method alone**: sorted (25,33,49) has N=40425, S=105, r=385 integer, and 49<(25−1)(33−1)=768. None of 25,33,49 divides 385. Thus no choice of D axis admits uniform integer R=r/d. Consequently no binary direct common-sign certificate for this perfect strict balanced format in ANY choice of roles. This says nothing about actual generic rank (it may already follow from other proven AOP results); mixed operations or other exact gates remain legitimate.

No Lean/H3, no numerical witness, no new rank assertion for a shape lacking this sufficient gate. Preserve prior cap-free physical proof separately; this is an arithmetic consequence only.

