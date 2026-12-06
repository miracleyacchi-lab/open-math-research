from verify import uniform
for p in (1009,1013):
    for a,b,c,m,t in [(7,7,16,4,2),(9,9,32,6,3),(9,10,34,6,3),(10,10,27,6,2),(12,12,44,8,3)]:
        uniform(a,b,c,m,t,p,False)
