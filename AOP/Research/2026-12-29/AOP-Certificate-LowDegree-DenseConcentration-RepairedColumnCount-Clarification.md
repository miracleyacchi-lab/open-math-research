# Exact dense concentration count clarification

In the dense near-lower-angle highrow concentration source, use the CONNECTED affected-highcol count from its §3 throughout every literal gate, rather than the preliminary ceil count in §1:

    A=(p+1)T,
    k_s=ceil(A/(q+1)) if A mod (q+1)>0,
    k_s=A/(q+1)+1 if A mod (q+1)=0.

For growing T all these k_s affected HH-only cols have positive special incidence; if divisible, split the last full-special group's q+1 special incidences into TWO positive partial-col groups instead of one (e.g. 1 and q), giving k_s as above, at least one ordinary incidence, and a connected special subgraph by same-sector two-switch. Then ALWAYS use the exact
    E_extra=(q+1)k_s,  S=C E_extra,  E_ord=E−E_exc,fix−E_extra,
and V_tw=C A (old multi-target pole) or A (new exact cycle block), as applicable. In particular every literal capacity inequality is imposed with this possibly larger S and smaller E_ord; no inference from the preliminary ceil gate at equality. Asymptotic E_extra=A+O_W(1), E_ord=mq/p+O_W(1), strict angular intervals and all other proofs unchanged. The bounded-T earlier distinct-special-column construction remains separate.
