"""Emit exact row-operation receipts for one archived BAND endpoint.
This instrumenter does not change the original solver or assert any Lean proof.
Usage: python3 instrument_quick.py quick.cpp quick-traced.cpp
Run the built binary on one archived triple; stdout = original receipt, stderr = trace.
"""
from pathlib import Path
from sys import argv
from hashlib import sha256
src,dst=map(Path,argv[1:])
raw=src.read_bytes()
assert sha256(raw).hexdigest()=="8788bc98dc930fd9202f46af29414e0591870f8d8adc7d2a7b90cc3aecadc826"
s=raw.decode()
def replace(old,new):
    global s
    assert s.count(old)==1, old
    s=s.replace(old,new)
replace('Mat ker(Mat A){','''const char* traceStage="pairs";
int traceLabel=0;
void traceMat(const char* key,const Mat& A){
    cerr<<"mat "<<key<<" "<<A.m<<" "<<A.n;
    for(U v:A.a)cerr<<" "<<v%P;
    cerr<<"\\n";
}
Mat ker(Mat A){
    cerr<<"kernel "<<traceStage<<" "<<traceLabel<<"\\n";
    traceMat("input",A);''')
replace('        U inv=invs[A[b][j]%P];','        U inv=invs[A[b][j]%P];\n        cerr<<"pivot "<<b<<" "<<j<<" "<<i<<" "<<inv<<"\\n";')
replace('            if(q)add(A[h]+j+1,A[b]+j+1,P-q,n-j-1);','''            if(q){
                cerr<<"elim "<<b<<" "<<j<<" "<<h<<" "<<q<<"\\n";
                add(A[h]+j+1,A[b]+j+1,P-q,n-j-1);
            }''')
replace('    if(!d)return N;','    if(!d){traceMat("basis",N);return N;}')
replace('    return N;\n}', '    traceMat("basis",N);\n    return N;\n}')
replace('    Mat N=ker(move(pairs));','    traceStage="pairs"; traceLabel=0;\n    Mat N=ker(move(pairs));')
replace('                live[i]=ker(arms(i));','                traceStage="slice"; traceLabel=i;\n                live[i]=ker(arms(i));')
replace('        Mat B=ker(product(arms(c+j),V));','''        traceStage="window"; traceLabel=j;
        cerr<<"window "<<j<<" "<<lo<<" "<<hi<<" "<<end<<" "<<nlo<<" "<<d<<" "<<D<<"\\n";
        Mat B=ker(product(arms(c+j),V));''')
dst.write_text(s)
