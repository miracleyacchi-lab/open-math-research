"""Generate a cross-check with a different self-supply enumeration and final step."""
from pathlib import Path
s = Path(__file__).with_name("chains.cpp").read_text()
def replace(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new)
replace("constexpr U SV=10000000;", "constexpr U SV=12000000;")
replace("""for(int k=0;k<=e;k++)for(int sign:{-1,1}){
            Z t=k*(Z(1)<<max(0,l-j))+sign;""", """for(int c=1;c<=2*e;c+=2){
            if(M%c!=0)continue;
            Z t=M/c;""")
replace("if((e&(e-1))&&y>hi)continue;", "")
replace("if(st.h&&s==1&&free==1){last(st,lo,hi);return;}", "")
replace("if(free<=1&&hi>100){", "if(free<=1&&hi>160){")
replace("if(hi>100000&&n<=45){", "if(hi>65000&&n<=45){")
replace("if(A>g*1000){", "if(A>g*1360){")
replace("if(p>1000||p*p>z)break;", "if(p>300||p*p>z)break;")
replace("for(U p:primes){\n        if(p>1000)break;", "for(U p:primes){\n        if(p>500)break;")
print(s, end="")
