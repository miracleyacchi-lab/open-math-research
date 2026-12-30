"""Exclude large third heads after the two specified chains (5),(7,13)."""
from pathlib import Path
import subprocess,sys
s=subprocess.check_output([sys.executable,str(Path(__file__).with_name('extra.py'))],text=True)
s=s.replace("    ++trials[s];","""    ++trials[s];
    if(prefix.size()==2&&x<17)return;""")
s=s.replace("    init();","""    assert(sizeB>=13&&sizeB<=16&&minimumFirst==5&&maximumFirst==7&&
           leastRestrict==7&&maxRestrict==9&&firstTail==5&&secondTail==13);
    cout<<"third at least 17"<<endl;
    init();""")
print(s,end="")
