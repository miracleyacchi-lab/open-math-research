from pathlib import Path as P
d=P(__file__).resolve().parent;w=d.parent;stock='U5V24AuthenticAbbreviationAttributesFor562OriginalValuesDec27';bank='U5UnconditionalLowFourOwnerPhysicalBudgetsFromTheActualFrameDec27';strp='U5LowFourOwnerAllWidths100InTheActualInitialOffsetsDec27'; term='U5FullOriginalLow28FourOwnerMatchAndGridDec27'
def new(n,s):
 with (d/n).open('x') as f:f.write(s)
s=(w/'U5Low192Low28BankSourceSameDec27.lean').read_text();stop=s.index('theorem occupiedLow28 ');hdr=s[:s.index('theorem mass_boundLow28 ')]
new(bank+'.lean',s[:stop].replace('import U5Original25CacheLowDegreePhaseAndPhysicalFrameOnActual395Dec27','import '+stock)+'#print axioms budgetLow28\n#print axioms filler_countLow28\nend\nend RectangularH3.V24Central.Frame738\n')
new(term+'.lean','import '+bank+'\nimport FC16OriginalV24FourBankMathematicalBodyDec27\nimport FC16OriginalV24TransfersMathematicalBodyDec27\n'+hdr[hdr.index('open RectangularH3 '):]+s[stop:])
s=(w/'U5Low192Low28StripSourceSameDec27.lean').read_text();stop=s.index('theorem lowStrip28 ');head=s[:s.index('/--')]
new(strp+'.lean',s[:stop].replace('import U5Low192Low28BankSourceSameDec27','import '+stock)+'#print axioms lowUniform28\nend RectangularH3.V24Central\n')
new('U5ActualAtLeastWidth100AllInitialOffsetsAtMost12FourOwnerGridDec27.lean','import '+term+'\n'+head.replace('import U5Low192Low28BankSourceSameDec27','import '+strp)+s[stop:])
s=(w/'SlimFifthLowWide192OriginalBodyDec27.lean').read_text().replace('import U5Low192Low28StripSourceSameDec27','import U5ActualAtLeastWidth100AllInitialOffsetsAtMost12FourOwnerGridDec27');new('U5OriginalEntireLowWidth192ComposedFromBothActualReceiverBanksDec27.lean',s)
new('stages.txt',strp+'\n'+bank+'\n')
