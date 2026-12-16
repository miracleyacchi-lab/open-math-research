# Multirow coloured chart supplement

Build AxisMultiControl then AxisMultiDirect then AxisMultiProfile after
the AxisGraph and AxisFree packets plus OverlapLift; use Lean 4.33.1:
lean -M3800 -j1 -DwarningAsError=true --root=. -o N.olean N.lean.
The .log files contain the Lean axiom reports. Dependency hashing is the
same as for the graph packet.

M: AxisGraph.grid_profiles, for a≥4 and ab=R+L+d. Choose packets with
n labels, h relations, n≤min(b,R), total n≥R, total h≤R−c. In each
packet choose marks m_i and slots K_i for d+1 colours, with
sum m_i=n, sum K_i≤b+a−3, and 1≤m_i≤K_i and n≤m_i+h(K_i+1).
These integer hypotheses imply a genuine GridSpan a b c R. Each target
colour admits splitting its outside labels into h bins. Separate
specializations prove open rank conditions, intersected before the
pair and Gale choices, and common actual pairs serve all packets.
O: not all strict formats are shown to admit these profiles. No
unconditional proof of all H3 or independent kernel acceptance claimed.
