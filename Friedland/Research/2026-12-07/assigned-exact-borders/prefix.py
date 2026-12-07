import numpy as np
from five_control import control,rank
from universal_border import X5,Y5,Z5
from reduced_border_strong import construct
from reduced_border import literal
A=control(np.arange(1,6),X5,Y5,Z5);assert rank(A[:12])==12 and rank(A)==15;print('REPRESENTED_GADGET_5 prefix',rank(A[:12]),'full',rank(A))
X=np.array([[77,84,12],[60,8,29],[44,4,59]]);Y=np.array([[98,95],[60,41],[79,93]]);Z=np.array([[91,0],[69,72],[19,51]])
A=control(np.arange(1,4),X,Y,Z);assert rank(A[:8])==8 and rank(A)==9;print('REPRESENTED_GADGET_3 prefix',rank(A[:8]),'full',rank(A))
for m in [5,6]:
 old,extra=construct(5,m,5,8145);shape,p=literal(5,m,old[:-1],extra);_,r=literal(5,m,old,extra)
 assert r==shape[0] and r-p==(5*(2*m-3))%4
 print('REPRESENTED_L5',m,'prefix',p,'full',r)
