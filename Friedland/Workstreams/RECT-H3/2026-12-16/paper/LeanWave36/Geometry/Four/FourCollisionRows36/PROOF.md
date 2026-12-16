# Packed binary identity: all rows and all links

This part concerns the exact checks only. It does not by itself claim
that an augmented matrix proves a genuine tangent statement. The
independent bridge is separated deliberately.

Each row of the response matrix is encoded in a natural number. Bit j
is the coefficient for product-basis target j. Products of nonzero bits
select a response word and summation modulo 2 is XOR. CollisionWord35
checks both edge indices, the equality of the original first vectors,
the XOR of the two directions, and every coordinate of the paired
middle and third vectors. CollisionChunk35 only replaces a long shift
by two shorter shifts, proving that the resulting bit is unchanged.

The 53 input quadruples give 138 ordered edges. The response list
contains 3,180 words for original columns and 138 additional words.
For each first and middle coordinate, the checked expression evaluates
all 32 third coordinates. The 96 groups in 12 modules certify that
the result is the single one-bit target word on every row, not just
on sampled entries. The final module conjoins these equalities with
all edge checks. Formally, valid data 4 24 32 53 138=true. The Python
generator is not used as a proof rule.
