"""Generate only dimension ranges; each result is checked in the Lean kernel.
The production replay never includes the separately checked 2,606 receipts."""
import pathlib,sys
dest=pathlib.Path(sys.argv[1])
start=int(sys.argv[2]) if len(sys.argv)>2 else 25
stop=int(sys.argv[3]) if len(sys.argv)>3 else 47
block=int(sys.argv[4]) if len(sys.argv)>4 else 2
verified={(25,76),(25,77),(25,99),(31,55),(36,102),(42,139),(47,187)}
print('CenteredPairedWidthRange')
for a in range(start,stop+1):
    b=a
    while b<4*a:
        if (a,b) in verified: b+=1;continue
        n=1
        while n<block and b+n<4*a and (a,b+n) not in verified:n+=1
        stem=f'CenteredProductionA{a:02}B{b:03}'
        (dest/(stem+'.lean')).write_text(f'''import CenteredPairedWidthRange
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
theorem range_{a}_{b}_ok : checkWidthRange {a} {b} {n} = true := by decide +kernel
#print axioms range_{a}_{b}_ok
end RectangularH3.Centered.ResidueGridAudit
''')
        print(stem);b+=n
