# D7 physical chart candidate for (13,36,360;414)

The intended chart has 18 disjoint Gale blocks, each with 3 donors and 20 owners, on the same actual pair coordinates and the corresponding physical third-factor gluing. There are eight colours. The six colours with 6 slots and two colours with 5 slots account for exactly B+A=46 positions. Real mark counts are (3,2,2,2,2,2,5,5). For each colour the unmarked-in-that-colour coefficients see 3*(slots+1) rows, namely three donor equations at the base and at each true/auxiliary slot. Thus sizes before picking the minor are 21x20, five 21x21, and two 18x18. Selected rows of colour 0 are explicit, not assumed to be a square chart without selecting.

The literal pair list has cardinal B+(B-G)+A*(B-1)=414. Exact integer candidate coefficients/row selections are reproduced by:

    python3 generate.py > certificate.json
    python3 emit_chart.py
    python3 emit_colours.py

The scripts do not replace Lean. The eight mod101 inverse products are reproducible finite arithmetic verification in Python, not a Lean receipt. The displayed actual gluing theorem requires injectivity of the literal complex scaled matrices. Only modules with separate strict and independent outputs may be treated as accepted. This candidate does not change the official remaining scope.

D8 caution: for (13,38,375;437), the simple disjoint-mark AxisGraph family would require a total of 62 donor and 375 owner labels. With G=9 and B+A=48, summing the per-colour necessary local row-count condition gives 8(d+o) <= 57d, or o <= 49d/8. A single block must also have d+o<=38. For 0<=d<=7, integral o is at most 6d; for d>=8, o<=38-d<=6d. Hence the whole disjoint family supplies at most 372 owners, too few. This is only an obstruction to this specific direct block layout, not a nonexistence assertion for GridSpan or for other saved constructive D8 routes.
