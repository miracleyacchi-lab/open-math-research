"""Build a variant that accepts one explicit initial condition at a time."""
from pathlib import Path
s=Path(__file__).with_name("chains.cpp").read_text()
s=s.replace("int sizeB;", "int sizeB; U minimumFirst=3,maximumFirst=ULONG_MAX,firstTail=0,secondTail=0;")
s=s.replace("    ++trials[s];", """    ++trials[s];
    if(prefix.empty()&&(x<minimumFirst||x>=maximumFirst))return;
    if(prefix.size()==1&&firstTail&&prefix[0].y!=firstTail)return;
    if(prefix.size()==2&&secondTail&&prefix[1].y!=secondTail)return;""")
s=s.replace("    assert(argc==2||argc==7||argc==11);","""    assert(argc==8);
    minimumFirst=stoul(argv[4]);maximumFirst=stoul(argv[5]);
    firstTail=stoul(argv[6]);secondTail=stoul(argv[7]);
    cout<<"first ["<<minimumFirst<<","<<maximumFirst<<") firstTail "<<firstTail
        <<" secondTail "<<secondTail<<endl;
    argc=7;argv[4]=const_cast<char*>("0");argv[5]=const_cast<char*>("1");argv[6]=const_cast<char*>("0");""")
s=s.replace("constexpr int CAP=16;", "constexpr int CAP=26;")
print(s,end="")
