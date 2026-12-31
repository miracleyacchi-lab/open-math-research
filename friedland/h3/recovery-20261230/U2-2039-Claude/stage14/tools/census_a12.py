# Search-only census (not a proof): a>=12 residual upper bound with extra scope layers
# (paid1127, keep1117 part, bounds986, residual40, Corr715, model, 12 hits, hard).
import sys, collections
sys.path.insert(0,'/home/claude/results'); sys.path.insert(0,'/home/claude/u2work/deliver8/tools')
import census_after1326 as C
import residual_after1328 as Rz
def bounds986(a,b,d,l):
    for j in range(5, a-8+1):
        if 3*j*j+5*j<=2*b and not ((j-2)*d<l): return False
    return True
def residual40(a,b,d):
    return (2<=d and (b<100 or a<2**min(d,60)+6) and (b<25000 or 4*a<b) and (b<3500 or 4*a<b or d<16)
            and (a<40 or b<156 or 4*d<b) and (a<26 or b<4*a or a*d<4*b) and (a<30 or b<10*a or (a-6)*d<b+10*a))
def paid1127a(a,b,E,d,l):
    return a>=12 and E<=3*b and ((b>=57 and l<=3*d) or (b>=111 and 3*l<=10*d))
def keep_m(a,b,E,d):
    return not(b>=600 and a>=12) or (d>0 and E//d>=8)
def rows(a,b):
    out=[]; l=a+b-2
    for c,r in C.right_ends(a,b):
        if not C.residual(a,b,c,r): continue
        E=a*b-r; d=E-l
        if paid1127a(a,b,E,d,l) or not keep_m(a,b,E,d) or not bounds986(a,b,d,l) or not residual40(a,b,d): continue
        if Rz.corr715(a,b,E,r,d,l) or C.closed_by_model(a,b,c,r,E,d) or Rz.hits(a,b,c,r,E,d) or not Rz.hard(a,b,c,r): continue
        out.append((c,r,E,d,l))
    return out
if __name__=='__main__':
    for a,b in [(100,100),(60,60),(39,86),(12,63),(100,169)]:
        R=rows(a,b); print(a,b,len(R),R[:2])
