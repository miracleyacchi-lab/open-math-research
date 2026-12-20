from pathlib import Path
p=Path('/tmp/h3-conn/src')
for l in range(9,116,4):
 r=min(l+4,116);n=f'ThirdNegativeArithmeticRows{l}To{r-1}'
 (p/(n+'.lean')).write_text(f'''import ThirdNegativeArithmeticModel
namespace RectangularH3.ThirdNegativeArithmetic
set_option maxRecDepth 22000
set_option maxHeartbeats 26000000
theorem checkedRows{l}To{r-1} : (List.range' {l} {r-l}).all rowMatches = true := by decide +kernel
#print axioms checkedRows{l}To{r-1}
end RectangularH3.ThirdNegativeArithmetic
''')
