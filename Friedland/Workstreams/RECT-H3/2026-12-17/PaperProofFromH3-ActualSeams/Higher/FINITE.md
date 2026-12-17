# The intermediate HIGHER gate checks intervals, not tensor ranks

The width range (65le b<350), (9le ale b), (2b<Ele3b) also has an exact gate replay. The inputs are the fixed HIGHER §§1–3 at `72f08c7bb48c600aeeb26a8b768d110bcc00f6b8`, path `Friedland/Workstreams/RECT-H3/2026-12-16/five-rows-and-third-width`. The strictly disjoint master row 3 starts at (a=13), (cge L+5); smaller (a) can use the same lemma only where their own row cites it.

At fixed (a,b,E), the full interval of strict long (c) is
[
 maxigl(L+1,lfloor(R-1)L/(E+1)floor+1igr)
 le cle
 minigl((a-1)(b-1)-1,lfloor RL/Efloorigr).
]
It follows by writing (R-1<abc/(L+c)le R), with denominators positive. HIGHER uses the earliest endpoint even if earlier branches also handle it. Put (D=c-L>0), (U=L/D), (Q=E/L) and (u=Q-1>0). Both (C_2=Q+(1+U)/u) and (C_3=1+u(1+U)+1/u) decrease with (c), while (C_1=Q^2/u) is fixed. The alternate small bound improves or is unchanged (it removes (U) under its separate constant gates). The large refinement uses
[
 fDL-L^3 ge (a+k-3)(f^2-L^2)
]
with the additional fixed (f=E-Lge L); increasing (c) preserves it. Its improved bound (C_1) is never worse. Thus the same integer witness (k,t) certifies the whole interval, without imposing any monotonicity of the contact spaces. The reserve dimensions, divisibility by no variable, and discounts are evaluated only at fixed (a,b,E,k,t). The masks here are scalar comparisons; apply the genuine core and reserve geometry to conclude full rank separately.

`python3 higher.py | diff -u higher.log -` replayed byte-for-byte: 13,616,897 nonempty intervals of the broader local HIGHER gate after the two prior exits, representing 509,632,671 triples. This is **not** that many rank computations or that many live master-row formats. Keep the broader verified gate as a reusable lemma; no full tangent matrices enter this replay.
