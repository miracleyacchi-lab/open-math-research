from actual_witnesses import cert
for a,b,c in [(5,32,89),(5,34,94),(6,34,123),(6,36,129)]:
 s=7400000+100000*a+100*b+c
 answer=cert(a,b,c,s)
 assert answer[0], (a,b,c,answer)
 print(a,b,c,s,answer)
