"""Count exact finite interface domains and the overlap with E <= L+6.
This is an arithmetic scope audit, not a rank computation or a Lean proof.
"""

FIELDS = ("braid", "centered", "upper47")

def rows(a, field):
    if field == "braid":
        bs = range(4*a, 400*a)
    else:
        bs = range(a, 4*a)
    for b in bs:
        L = a+b-2
        lo, hi = b+1, (a-1)*(b-1)-1
        if field == "braid":
            lo, hi = max(lo, L+5), min(hi, L+b)
        elif field == "centered":
            lo, hi = max(lo, L+5), min(hi, 2*L-6)
        else:
            lo = max(lo, 2*L-5)
        if lo <= hi:
            yield b, L, lo, hi

def count(field):
    n = known = 0
    for a in range(25, 48):
        for b, L, lo, hi in rows(a, field):
            n += hi-lo+1
            # E=floor(abL/(L+c)); E<=L+6 iff
            # (L+7)*(L+c)>abL, by positivity of the denominator.
            c_min = a*b*L//(L+7)-L+1
            known += max(0, hi-max(lo,c_min)+1)
    return n, known

if __name__ == "__main__":
    for f in FIELDS:
        total, certified = count(f)
        print(f"{f}\t{certified}/{total}\t{100*certified/total:.6f}%")
