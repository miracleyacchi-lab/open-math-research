from verify import *
CERTIFIED={(41,47),(35,56),(33,44),(39,72),(33,83),(37,92),(31,36),(31,42),(31,44),(31,72)}
if __name__=='__main__':
    out=scan_flexible(lambda a,m:(a,m) in CERTIFIED or bounds(a,m,True) or flexible(a,m))
    assert all(not out[a][1] for a in range(31,50,2))
    print('Remaining first axes:',[a for a in out if out[a][1]])
