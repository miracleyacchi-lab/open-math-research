# Exact diagonal growth of genuine marked charts

Ramp q a p w y u v records three actual charts, not just dimension
inequalities. An elbow of size (2q,q,3q) uses q² arms on each side.
An A-split and a C-split then take
(a,p,w,y,u,v) to (a+2q,p+q²,w+3q,y+u+v,u+q²,v+q²)
without changing the budget identities or losing the side charts.
Ramp.grow iterates this process for every natural k. WideRamp35
imports WideHalf35.

WideRampData35 and WideRampRows35 (import WideRecord29, then the
data module) provide kernel-checked elbow trees and 18 denominator-3
and 32 denominator-4 interlocking seed triples, including all three
geometries per record. Growth and the ensuing height lift are distinct
operations. This directory records the actual geometric core, not
the final H3 application.
