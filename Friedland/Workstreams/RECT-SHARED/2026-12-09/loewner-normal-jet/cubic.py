from general import rank_pair
for b,c in [(8,11),(10,13),(12,16),(14,17),(16,20),(20,25)]:
    a=4;r=(a*b*c+a+b+c-3)//(a+b+c-2);bound=max(0,(3*b-r)*(2*c-r)-2*r)
    assert 2*b<=r<=min(3*b,2*c)
    print('lower bound',b,c,r,bound,flush=True)
    for p in (1009,1013):
        assert rank_pair(a,b,c,p,True)>=bound
print('cubic obstruction controls 12/12',flush=True)
