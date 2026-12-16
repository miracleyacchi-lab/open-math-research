"""Independent direct strict-dimension counts for the two bounded seams."""
import json

def counts(amin,amax,bmax):
    ans=dict(short=0,early=0,third_width=0,lower=0,upper=0)
    for a in range(amin,amax+1):
        for b in range(a,bmax(a)+1):
            L=a+b-2
            for c in range(b+1,(a-1)*(b-1)):
                if c<=L:
                    ans["short"]+=1
                elif c<=L+4:
                    ans["early"]+=1
                elif a*b*L//(L+c)<=3*b:
                    ans["third_width"]+=1
                elif c<=2*L-6:
                    ans["lower"]+=1
                else:
                    ans["upper"]+=1
    return ans

small=counts(13,24,lambda a:64)
middle=counts(25,47,lambda a:4*a-1)
assert list(small.values())==[9064,2232,224761,26430,103368]
assert list(middle.values())==[87492,9936,4771350,292560,3108036]
for name,z in [("small",small),("middle",middle)]:
    print(name,sum(z.values()),json.dumps(z,separators=(",",":")))
