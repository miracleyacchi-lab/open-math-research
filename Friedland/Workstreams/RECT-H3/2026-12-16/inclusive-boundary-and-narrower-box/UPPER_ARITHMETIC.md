# Exact high-third consequences without asymptotic rounding

Let \(h=E-L,\ k=\lfloor E/a\rfloor,\ n_0=k-h\). The reviewed [upper transfer theorem](UPPER_TRANSFER.md) and [edge sharpening](UPPER_EDGE.md) give full H3 whenever
\[
                    a\ge5,\quad h\ge a-2,\quad k\ge4a,\quad n_0\ge1 .
\]
The final condition is exactly \(b-(a-1)h\ge2\), since \(E=b+a-2+h\). No parity, denominator or slack requirement is added.

**Consequence.** For all strict \(a\ge5,\ b\ge4a^2,\ c\ge(a-2)b+1\), H3 holds. Write \(s=a-1\). Since \(h=\lfloor ab L/(L+c)-L\rfloor\) is nonincreasing in \(c\), the largest value in this sector occurs at \(c_0=(a-2)b+1\). There
\[
       s h\le\frac{(b+s-1)(b-s)}{b+1}
          = b-2-\frac{s(s-1)-2}{b+1}<b-2.
\]
Hence the last condition holds, and \(k\ge4a\) follows from \(E\ge b\) and the width bound. If \(h<a-2\), the previously covered normal dimensions through nine and the axis-sum theorem apply: \(h^2-2h+2<a+b\) is implied by \(b\ge4a^2\). Otherwise apply the transfer theorem. This replaces \((100a)^{12}\) by \(4a^2\) in this explicit higher-third sector only.

The [full-five quotient](FULL_FIVE.md) supplies a second independent, effective high-ratio gate, \(b\ge100a^2,\ 250(E-b)\le19b\), using actual full projected pair tangents and no small-contact genericity assumption. 

**No width cutoff in the highest ratio strip.** Every strict \(c>L,\ a\ge5,\ 250(E-b)\le19b\) is covered. For \(a\ge7\), apply [FULL_MULTIBATCH.md](FULL_MULTIBATCH.md), §4. For \(a=5,6\), if \(b<4a^2\) then \(h\le (19/250)b-(a-2)<7\), already closed. For \(b\ge4a^2\), use the small-\(h\) theorem if \(h<a-2\); otherwise \(k\ge4a\) and
\[
  b-(a-1)h\ge \big(1-19(a-1)/250\big)b+(a-1)(a-2)\ge2
\]
by \(a\le6\). The edge transfer theorem applies. This supplements the effective high-ratio sector without imposing a hidden width threshold.

**Two exact boundary offsets.** The [return transfer](UPPER_LAST_OFFSETS.md) independently covers every plateau with \(b=(a-1)h+t\), \(t\in\{0,1\}\), \(h\ge(a-1)^2\). In particular the all-\(a\) high strip extends to
\[
       c\ge(a-2)b-1,\qquad b\ge\max\{4a^2,(a-1)^3+1\}.
\]
To see this, monotonicity of \(h\) and \(s=a-1\) give \(sh\le b\) at \(c=(a-2)b-1\): the difference of the unfloored \(sh\) from \(b\) is \((2b-s(s-1)(s-2))/(sb+s-2)<1\). If \(b-sh\ge2\), apply the edge gate or the small-\(h\) theorem as above. Otherwise the two offsets give \(h\ge s^2\) by the imposed width, so the exact return-transfer plateau theorem applies directly at the given \(c\). No monotonicity claim is made about other plateau families.
