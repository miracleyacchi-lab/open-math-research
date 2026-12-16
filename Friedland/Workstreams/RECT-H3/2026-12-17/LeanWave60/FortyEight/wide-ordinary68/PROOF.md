# Real fixed ordinary cells while preserving the exceptional restriction

For one owner write A for the first axis and B for the second. In a coordinate chart, delete the union of that owner's marked and exceptional row directions and separately delete the union of its marked and exceptional column directions. Write the two coordinate deletion projections as p_A and p_B.

An ordinary test is a value of a bilinear form on an actual pair of vectors x(t,j), y(t); for each ordinary second label t let j range over the first vectors assigned to that column. Assume the projected x(t,j) are independent in A for each fixed t, and the projected y(t) are independent together in B.

1. Given arbitrary values v(t,j), define a first-axis functional L_t taking those values at p_A x(t,j). Linear independence and extension to the full first axis give L_t for each t.
2. Define a second-axis linear map M into the dual of the first axis with M(p_B y(t))=L_t. This extension uses only independence of the specified second list.
3. Set the entries of the correction matrix at basis directions e_i,e_k to M(p_B e_k)(p_A e_i). Its evaluation on actual outer products x(t,j) times y(t) is v(t,j), because both sides are bilinear and agree on the coordinate atoms. If i or k is deleted, the corresponding projected vector is zero. Therefore the correction vanishes on every protected row and column.
4. Given an existing form F, use the desired value minus F's current value as v(t,j), then add the correction. This retains all prior protected cells.
5. Start the two owners with the previously proved common exceptional-arm prescription. Apply step 4 to each owner separately, protecting its owner marks and *all* exception rows and columns. The weight-mixed exceptional prescription is unchanged. In particular the same two adjusted forms still realize all exception labels simultaneously.

This is the ordinary rectangular-cell part of the fixed-label step. It imposes no rank conclusion for arbitrary additional normalized or exterior equations, and does not yet show that the requested independent projected lists exist for a global integer-budget label assignment.
