import U2Bare120
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65000
def route0:Plan:=rotate 5 46 (fun j=>[4,6,4,4,5][j]?.getD 0)
theorem hit0 : pass 5 16 25 46 route0=true:=by decide +kernel
def route1:Plan:=rotate 5 48 (fun j=>[4,5,4,5,4][j]?.getD 0)
theorem hit1 : pass 5 17 25 48 route1=true:=by decide +kernel
def route2:Plan:=rotate 5 51 (fun j=>[4,7,5,5,5][j]?.getD 0)
theorem hit2 : pass 5 18 27 51 route2=true:=by decide +kernel
def route3:Plan:=rotate 5 52 (fun j=>[5,5,5,5,6][j]?.getD 0)
theorem hit3 : pass 5 18 28 52 route3=true:=by decide +kernel
def route4:Plan:=rotate 5 53 (fun j=>[5,5,5,5,5][j]?.getD 0)
theorem hit4 : pass 5 19 27 53 route4=true:=by decide +kernel
def route5:Plan:=rotate 5 54 (fun j=>[5,5,5,5,5][j]?.getD 0)
theorem hit5 : pass 5 19 28 54 route5=true:=by decide +kernel
def route6:Plan:=rotate 5 56 (fun j=>[4,8,5,5,5][j]?.getD 0)
theorem hit6 : pass 5 20 29 56 route6=true:=by decide +kernel
def route7:Plan:=rotate 5 57 (fun j=>[5,6,6,5,7][j]?.getD 0)
theorem hit7 : pass 5 20 30 57 route7=true:=by decide +kernel
def route8:Plan:=rotate 5 58 (fun j=>[6,6,5,6,5][j]?.getD 0)
theorem hit8 : pass 5 20 31 58 route8=true:=by decide +kernel
def route9:Plan:=rotate 5 58 (fun j=>[5,6,5,6,4][j]?.getD 0)
theorem hit9 : pass 5 21 29 58 route9=true:=by decide +kernel
def route10:Plan:=rotate 5 59 (fun j=>[5,6,6,6,6][j]?.getD 0)
theorem hit10 : pass 5 21 30 59 route10=true:=by decide +kernel
def route11:Plan:=rotate 5 61 (fun j=>[5,8,6,5,5][j]?.getD 0)
theorem hit11 : pass 5 21 33 61 route11=true:=by decide +kernel
def route12:Plan:=rotate 5 61 (fun j=>[4,9,6,5,4][j]?.getD 0)
theorem hit12 : pass 5 22 31 61 route12=true:=by decide +kernel
def route13:Plan:=rotate 5 62 (fun j=>[6,7,6,6,8][j]?.getD 0)
theorem hit13 : pass 5 22 32 62 route13=true:=by decide +kernel
def route14:Plan:=rotate 5 63 (fun j=>[6,6,6,6,5][j]?.getD 0)
theorem hit14 : pass 5 22 33 63 route14=true:=by decide +kernel
def route15:Plan:=rotate 5 64 (fun j=>[6,6,6,6,6][j]?.getD 0)
theorem hit15 : pass 5 22 34 64 route15=true:=by decide +kernel
def route16:Plan:=rotate 5 63 (fun j=>[6,6,6,6,5][j]?.getD 0)
theorem hit16 : pass 5 23 31 63 route16=true:=by decide +kernel
def route17:Plan:=rotate 5 67 (fun j=>[6,8,7,6,8][j]?.getD 0)
theorem hit17 : pass 5 23 36 67 route17=true:=by decide +kernel
def route18:Plan:=rotate 5 68 (fun j=>[7,7,6,7,6][j]?.getD 0)
theorem hit18 : pass 5 23 37 68 route18=true:=by decide +kernel
def route19:Plan:=rotate 5 67 (fun j=>[6,8,6,5,8][j]?.getD 0)
theorem hit19 : pass 5 24 34 67 route19=true:=by decide +kernel
def route20:Plan:=rotate 5 68 (fun j=>[7,7,6,7,5][j]?.getD 0)
theorem hit20 : pass 5 24 35 68 route20=true:=by decide +kernel
def route21:Plan:=rotate 5 69 (fun j=>[6,7,6,7,7][j]?.getD 0)
theorem hit21 : pass 5 24 36 69 route21=true:=by decide +kernel
def route22:Plan:=rotate 5 68 (fun j=>[6,7,6,7,4][j]?.getD 0)
theorem hit22 : pass 5 25 33 68 route22=true:=by decide +kernel
def route23:Plan:=rotate 5 71 (fun j=>[7,8,7,7,7][j]?.getD 0)
theorem hit23 : pass 5 25 36 71 route23=true:=by decide +kernel
def route24:Plan:=rotate 5 73 (fun j=>[8,8,7,8,6][j]?.getD 0)
theorem hit24 : pass 5 25 39 73 route24=true:=by decide +kernel
def route25:Plan:=rotate 5 71 (fun j=>[7,8,7,7,7][j]?.getD 0)
theorem hit25 : pass 5 26 34 71 route25=true:=by decide +kernel
def route26:Plan:=rotate 5 73 (fun j=>[8,9,6,7,5][j]?.getD 0)
theorem hit26 : pass 5 26 37 73 route26=true:=by decide +kernel
def route27:Plan:=rotate 5 74 (fun j=>[7,7,5,6,7][j]?.getD 0)
theorem hit27 : pass 5 26 38 74 route27=true:=by decide +kernel
def route28:Plan:=rotate 5 76 (fun j=>[7,8,7,7,8][j]?.getD 0)
theorem hit28 : pass 5 26 40 76 route28=true:=by decide +kernel
def route29:Plan:=rotate 5 73 (fun j=>[7,7,7,9,5][j]?.getD 0)
theorem hit29 : pass 5 27 35 73 route29=true:=by decide +kernel
def route30:Plan:=rotate 5 74 (fun j=>[7,7,6,7,8][j]?.getD 0)
theorem hit30 : pass 5 27 36 74 route30=true:=by decide +kernel
def route31:Plan:=rotate 5 77 (fun j=>[7,7,8,7,8][j]?.getD 0)
theorem hit31 : pass 5 27 39 77 route31=true:=by decide +kernel
def route32:Plan:=rotate 5 79 (fun j=>[7,8,6,7,7][j]?.getD 0)
theorem hit32 : pass 5 27 42 79 route32=true:=by decide +kernel
def route33:Plan:=rotate 5 76 (fun j=>[7,8,7,7,8][j]?.getD 0)
theorem hit33 : pass 5 28 36 76 route33=true:=by decide +kernel
def route34:Plan:=rotate 5 77 (fun j=>[7,7,8,7,8][j]?.getD 0)
theorem hit34 : pass 5 28 37 77 route34=true:=by decide +kernel
def route35:Plan:=rotate 5 79 (fun j=>[9,8,5,7,8][j]?.getD 0)
theorem hit35 : pass 5 28 40 79 route35=true:=by decide +kernel
def route36:Plan:=rotate 5 81 (fun j=>[8,10,8,8,8][j]?.getD 0)
theorem hit36 : pass 5 28 42 81 route36=true:=by decide +kernel
def route37:Plan:=rotate 5 82 (fun j=>[8,8,8,8,9][j]?.getD 0)
theorem hit37 : pass 5 28 43 82 route37=true:=by decide +kernel
def route38:Plan:=rotate 5 78 (fun j=>[7,8,5,7,4][j]?.getD 0)
theorem hit38 : pass 5 29 37 78 route38=true:=by decide +kernel
def route39:Plan:=rotate 5 79 (fun j=>[7,8,5,6,7][j]?.getD 0)
theorem hit39 : pass 5 29 38 79 route39=true:=by decide +kernel
def route40:Plan:=rotate 5 82 (fun j=>[8,8,8,8,9][j]?.getD 0)
theorem hit40 : pass 5 29 41 82 route40=true:=by decide +kernel
def route41:Plan:=rotate 5 83 (fun j=>[8,8,8,8,8][j]?.getD 0)
theorem hit41 : pass 5 29 42 83 route41=true:=by decide +kernel
def route42:Plan:=rotate 5 86 (fun j=>[8,10,8,7,8][j]?.getD 0)
theorem hit42 : pass 5 29 46 86 route42=true:=by decide +kernel
def route43:Plan:=rotate 5 81 (fun j=>[8,10,8,8,8][j]?.getD 0)
theorem hit43 : pass 5 30 38 81 route43=true:=by decide +kernel
def route44:Plan:=rotate 5 82 (fun j=>[8,8,8,8,8][j]?.getD 0)
theorem hit44 : pass 5 30 39 82 route44=true:=by decide +kernel
def route45:Plan:=rotate 5 83 (fun j=>[8,8,8,8,8][j]?.getD 0)
theorem hit45 : pass 5 30 40 83 route45=true:=by decide +kernel
def route46:Plan:=rotate 5 86 (fun j=>[8,11,9,8,8][j]?.getD 0)
theorem hit46 : pass 5 30 44 86 route46=true:=by decide +kernel
def route47:Plan:=rotate 5 87 (fun j=>[8,9,9,8,9][j]?.getD 0)
theorem hit47 : pass 5 30 45 87 route47=true:=by decide +kernel
def route48:Plan:=rotate 5 88 (fun j=>[8,9,8,9,8][j]?.getD 0)
theorem hit48 : pass 5 30 46 88 route48=true:=by decide +kernel
def route49:Plan:=rotate 5 83 (fun j=>[8,9,7,8,5][j]?.getD 0)
theorem hit49 : pass 5 31 39 83 route49=true:=by decide +kernel
def route50:Plan:=rotate 5 84 (fun j=>[8,8,5,6,8][j]?.getD 0)
theorem hit50 : pass 5 31 40 84 route50=true:=by decide +kernel
def route51:Plan:=rotate 5 86 (fun j=>[8,11,8,8,9][j]?.getD 0)
theorem hit51 : pass 5 31 42 86 route51=true:=by decide +kernel
def route52:Plan:=rotate 5 87 (fun j=>[8,9,9,8,10][j]?.getD 0)
theorem hit52 : pass 5 31 43 87 route52=true:=by decide +kernel
def route53:Plan:=rotate 5 89 (fun j=>[8,9,9,9,9][j]?.getD 0)
theorem hit53 : pass 5 31 45 89 route53=true:=by decide +kernel
def route54:Plan:=rotate 5 91 (fun j=>[9,12,10,9,9][j]?.getD 0)
theorem hit54 : pass 5 31 48 91 route54=true:=by decide +kernel
def route55:Plan:=rotate 5 92 (fun j=>[8,9,8,7,10][j]?.getD 0)
theorem hit55 : pass 5 31 49 92 route55=true:=by decide +kernel
def route56:Plan:=rotate 5 86 (fun j=>[8,10,8,8,9][j]?.getD 0)
theorem hit56 : pass 5 32 40 86 route56=true:=by decide +kernel
def route57:Plan:=rotate 5 87 (fun j=>[8,8,9,8,9][j]?.getD 0)
theorem hit57 : pass 5 32 41 87 route57=true:=by decide +kernel
def route58:Plan:=rotate 5 88 (fun j=>[8,9,8,9,8][j]?.getD 0)
theorem hit58 : pass 5 32 42 88 route58=true:=by decide +kernel
def route59:Plan:=rotate 5 89 (fun j=>[8,9,9,9,9][j]?.getD 0)
theorem hit59 : pass 5 32 43 89 route59=true:=by decide +kernel
def route60:Plan:=rotate 5 91 (fun j=>[9,13,11,9,9][j]?.getD 0)
theorem hit60 : pass 5 32 46 91 route60=true:=by decide +kernel
def route61:Plan:=rotate 5 92 (fun j=>[9,10,9,9,11][j]?.getD 0)
theorem hit61 : pass 5 32 47 92 route61=true:=by decide +kernel
def route62:Plan:=rotate 5 93 (fun j=>[9,9,9,9,8][j]?.getD 0)
theorem hit62 : pass 5 32 48 93 route62=true:=by decide +kernel
def route63:Plan:=rotate 5 94 (fun j=>[9,9,9,9,9][j]?.getD 0)
theorem hit63 : pass 5 32 49 94 route63=true:=by decide +kernel
def route64:Plan:=rotate 5 88 (fun j=>[8,10,6,8,4][j]?.getD 0)
theorem hit64 : pass 5 33 41 88 route64=true:=by decide +kernel
def route65:Plan:=rotate 5 89 (fun j=>[9,9,4,6,8][j]?.getD 0)
theorem hit65 : pass 5 33 42 89 route65=true:=by decide +kernel
def route66:Plan:=rotate 5 91 (fun j=>[9,13,10,9,9][j]?.getD 0)
theorem hit66 : pass 5 33 44 91 route66=true:=by decide +kernel
def route67:Plan:=rotate 5 92 (fun j=>[9,10,9,9,11][j]?.getD 0)
theorem hit67 : pass 5 33 45 92 route67=true:=by decide +kernel
def route68:Plan:=rotate 5 94 (fun j=>[9,9,9,9,9][j]?.getD 0)
theorem hit68 : pass 5 33 47 94 route68=true:=by decide +kernel
def route69:Plan:=rotate 5 97 (fun j=>[9,10,10,9,11][j]?.getD 0)
theorem hit69 : pass 5 33 51 97 route69=true:=by decide +kernel
def route70:Plan:=rotate 5 91 (fun j=>[9,12,9,9,9][j]?.getD 0)
theorem hit70 : pass 5 34 42 91 route70=true:=by decide +kernel
def route71:Plan:=rotate 5 92 (fun j=>[9,9,9,9,10][j]?.getD 0)
theorem hit71 : pass 5 34 43 92 route71=true:=by decide +kernel
def route72:Plan:=rotate 5 93 (fun j=>[9,9,9,9,9][j]?.getD 0)
theorem hit72 : pass 5 34 44 93 route72=true:=by decide +kernel
def route73:Plan:=rotate 5 94 (fun j=>[9,9,9,9,9][j]?.getD 0)
theorem hit73 : pass 5 34 45 94 route73=true:=by decide +kernel
def route74:Plan:=rotate 5 97 (fun j=>[8,10,8,7,10][j]?.getD 0)
theorem hit74 : pass 5 34 49 97 route74=true:=by decide +kernel
def route75:Plan:=rotate 5 98 (fun j=>[9,10,9,10,7][j]?.getD 0)
theorem hit75 : pass 5 34 50 98 route75=true:=by decide +kernel
def route76:Plan:=rotate 5 99 (fun j=>[9,10,10,10,10][j]?.getD 0)
theorem hit76 : pass 5 34 51 99 route76=true:=by decide +kernel
def route77:Plan:=rotate 5 93 (fun j=>[9,11,8,9,5][j]?.getD 0)
theorem hit77 : pass 5 35 43 93 route77=true:=by decide +kernel
def route78:Plan:=rotate 5 94 (fun j=>[9,9,4,6,8][j]?.getD 0)
theorem hit78 : pass 5 35 44 94 route78=true:=by decide +kernel
def route79:Plan:=rotate 5 96 (fun j=>[9,14,11,9,9][j]?.getD 0)
theorem hit79 : pass 5 35 46 96 route79=true:=by decide +kernel
def route80:Plan:=rotate 5 97 (fun j=>[9,10,10,8,11][j]?.getD 0)
theorem hit80 : pass 5 35 47 97 route80=true:=by decide +kernel
def route81:Plan:=rotate 5 98 (fun j=>[9,10,9,10,7][j]?.getD 0)
theorem hit81 : pass 5 35 48 98 route81=true:=by decide +kernel
def route82:Plan:=rotate 5 99 (fun j=>[9,10,10,10,10][j]?.getD 0)
theorem hit82 : pass 5 35 49 99 route82=true:=by decide +kernel
def route83:Plan:=rotate 5 101 (fun j=>[10,11,10,10,10][j]?.getD 0)
theorem hit83 : pass 5 35 51 101 route83=true:=by decide +kernel
def route84:Plan:=rotate 5 103 (fun j=>[10,10,8,9,8][j]?.getD 0)
theorem hit84 : pass 5 35 54 103 route84=true:=by decide +kernel
def route85:Plan:=rotate 5 96 (fun j=>[9,12,9,9,10][j]?.getD 0)
theorem hit85 : pass 5 36 44 96 route85=true:=by decide +kernel
def route86:Plan:=rotate 5 97 (fun j=>[9,9,10,9,10][j]?.getD 0)
theorem hit86 : pass 5 36 45 97 route86=true:=by decide +kernel
def route87:Plan:=rotate 5 98 (fun j=>[9,10,9,10,9][j]?.getD 0)
theorem hit87 : pass 5 36 46 98 route87=true:=by decide +kernel
def route88:Plan:=rotate 5 99 (fun j=>[9,10,10,10,10][j]?.getD 0)
theorem hit88 : pass 5 36 47 99 route88=true:=by decide +kernel
def route89:Plan:=rotate 5 101 (fun j=>[10,11,10,10,10][j]?.getD 0)
theorem hit89 : pass 5 36 49 101 route89=true:=by decide +kernel
def route90:Plan:=rotate 5 103 (fun j=>[10,11,9,10,8][j]?.getD 0)
theorem hit90 : pass 5 36 52 103 route90=true:=by decide +kernel
def route91:Plan:=rotate 5 104 (fun j=>[10,10,8,9,10][j]?.getD 0)
theorem hit91 : pass 5 36 53 104 route91=true:=by decide +kernel
def route92:Plan:=rotate 5 106 (fun j=>[10,11,10,10,11][j]?.getD 0)
theorem hit92 : pass 5 36 55 106 route92=true:=by decide +kernel
def route93:Plan:=rotate 5 98 (fun j=>[10,13,8,9,5][j]?.getD 0)
theorem hit93 : pass 5 37 45 98 route93=true:=by decide +kernel
def route94:Plan:=rotate 5 99 (fun j=>[11,9,4,6,9][j]?.getD 0)
theorem hit94 : pass 5 37 46 99 route94=true:=by decide +kernel
def route95:Plan:=rotate 5 101 (fun j=>[10,15,13,10,9][j]?.getD 0)
theorem hit95 : pass 5 37 48 101 route95=true:=by decide +kernel
def route96:Plan:=rotate 5 102 (fun j=>[10,12,10,8,11][j]?.getD 0)
theorem hit96 : pass 5 37 49 102 route96=true:=by decide +kernel
def route97:Plan:=rotate 5 103 (fun j=>[10,11,10,11,8][j]?.getD 0)
theorem hit97 : pass 5 37 50 103 route97=true:=by decide +kernel
def route98:Plan:=rotate 5 104 (fun j=>[10,10,8,9,10][j]?.getD 0)
theorem hit98 : pass 5 37 51 104 route98=true:=by decide +kernel
def route99:Plan:=rotate 5 106 (fun j=>[10,12,10,10,11][j]?.getD 0)
theorem hit99 : pass 5 37 53 106 route99=true:=by decide +kernel
def route100:Plan:=rotate 5 107 (fun j=>[10,10,11,10,11][j]?.getD 0)
theorem hit100 : pass 5 37 54 107 route100=true:=by decide +kernel
def route101:Plan:=rotate 5 108 (fun j=>[11,12,10,11,9][j]?.getD 0)
theorem hit101 : pass 5 37 56 108 route101=true:=by decide +kernel
def route102:Plan:=rotate 5 109 (fun j=>[10,11,9,10,10][j]?.getD 0)
theorem hit102 : pass 5 37 57 109 route102=true:=by decide +kernel
def route103:Plan:=rotate 5 101 (fun j=>[10,14,10,10,10][j]?.getD 0)
theorem hit103 : pass 5 38 46 101 route103=true:=by decide +kernel
def route104:Plan:=rotate 5 102 (fun j=>[10,10,10,10,12][j]?.getD 0)
theorem hit104 : pass 5 38 47 102 route104=true:=by decide +kernel
def route105:Plan:=rotate 5 103 (fun j=>[10,10,10,10,9][j]?.getD 0)
theorem hit105 : pass 5 38 48 103 route105=true:=by decide +kernel
def route106:Plan:=rotate 5 104 (fun j=>[10,10,10,10,10][j]?.getD 0)
theorem hit106 : pass 5 38 49 104 route106=true:=by decide +kernel
def route107:Plan:=rotate 5 106 (fun j=>[10,12,10,10,11][j]?.getD 0)
theorem hit107 : pass 5 38 51 106 route107=true:=by decide +kernel
def route108:Plan:=rotate 5 107 (fun j=>[10,10,11,10,11][j]?.getD 0)
theorem hit108 : pass 5 38 52 107 route108=true:=by decide +kernel
def route109:Plan:=rotate 5 109 (fun j=>[10,10,7,8,9][j]?.getD 0)
theorem hit109 : pass 5 38 55 109 route109=true:=by decide +kernel
def route110:Plan:=rotate 5 111 (fun j=>[11,13,11,11,11][j]?.getD 0)
theorem hit110 : pass 5 38 57 111 route110=true:=by decide +kernel
def route111:Plan:=rotate 5 112 (fun j=>[11,11,11,11,12][j]?.getD 0)
theorem hit111 : pass 5 38 58 112 route111=true:=by decide +kernel
def route112:Plan:=rotate 5 103 (fun j=>[10,13,7,9,5][j]?.getD 0)
theorem hit112 : pass 5 39 47 103 route112=true:=by decide +kernel
def route113:Plan:=rotate 5 107 (fun j=>[10,12,9,7,11][j]?.getD 0)
theorem hit113 : pass 5 39 51 107 route113=true:=by decide +kernel
def route114:Plan:=rotate 5 108 (fun j=>[10,11,9,10,7][j]?.getD 0)
theorem hit114 : pass 5 39 52 108 route114=true:=by decide +kernel
def route115:Plan:=rotate 5 109 (fun j=>[10,11,8,9,10][j]?.getD 0)
theorem hit115 : pass 5 39 53 109 route115=true:=by decide +kernel
def route116:Plan:=rotate 5 111 (fun j=>[11,13,11,11,11][j]?.getD 0)
theorem hit116 : pass 5 39 55 111 route116=true:=by decide +kernel
def route117:Plan:=rotate 5 113 (fun j=>[11,11,11,11,11][j]?.getD 0)
theorem hit117 : pass 5 39 57 113 route117=true:=by decide +kernel
def route118:Plan:=rotate 5 106 (fun j=>[10,14,10,10,11][j]?.getD 0)
theorem hit118 : pass 5 40 48 106 route118=true:=by decide +kernel
def route119:Plan:=rotate 5 107 (fun j=>[10,10,11,10,12][j]?.getD 0)
theorem hit119 : pass 5 40 49 107 route119=true:=by decide +kernel
def route120:Plan:=rotate 5 108 (fun j=>[10,11,10,11,9][j]?.getD 0)
theorem hit120 : pass 5 40 50 108 route120=true:=by decide +kernel
def route121:Plan:=rotate 5 109 (fun j=>[10,11,10,10,11][j]?.getD 0)
theorem hit121 : pass 5 40 51 109 route121=true:=by decide +kernel
def route122:Plan:=rotate 5 111 (fun j=>[11,13,11,11,11][j]?.getD 0)
theorem hit122 : pass 5 40 53 111 route122=true:=by decide +kernel
def route123:Plan:=rotate 5 112 (fun j=>[11,11,11,11,12][j]?.getD 0)
theorem hit123 : pass 5 40 54 112 route123=true:=by decide +kernel
def route124:Plan:=rotate 5 113 (fun j=>[11,11,11,11,11][j]?.getD 0)
theorem hit124 : pass 5 40 55 113 route124=true:=by decide +kernel
def route125:Plan:=rotate 5 116 (fun j=>[11,14,12,11,11][j]?.getD 0)
theorem hit125 : pass 5 40 59 116 route125=true:=by decide +kernel
def route126:Plan:=rotate 5 117 (fun j=>[11,12,12,11,12][j]?.getD 0)
theorem hit126 : pass 5 40 60 117 route126=true:=by decide +kernel
def route127:Plan:=rotate 5 118 (fun j=>[11,12,11,12,11][j]?.getD 0)
theorem hit127 : pass 5 40 61 118 route127=true:=by decide +kernel
def route128:Plan:=rotate 6 39 (fun j=>[3,3,3,3,3,3][j]?.getD 0)
theorem hit128 : pass 6 11 21 39 route128=true:=by decide +kernel
def route129:Plan:=rotate 6 45 (fun j=>[4,3,4,3,4,3][j]?.getD 0)
theorem hit129 : pass 6 13 23 45 route129=true:=by decide +kernel
def route130:Plan:=rotate 6 51 (fun j=>[4,4,4,4,4,4][j]?.getD 0)
theorem hit130 : pass 6 14 27 51 route130=true:=by decide +kernel
def route131:Plan:=rotate 6 51 (fun j=>[4,4,4,4,4,4][j]?.getD 0)
theorem hit131 : pass 6 15 24 51 route131=true:=by decide +kernel
def route132:Plan:=rotate 6 55 (fun j=>[4,5,6,4,4,5][j]?.getD 0)
theorem hit132 : pass 6 16 26 55 route132=true:=by decide +kernel
def route133:Plan:=rotate 6 57 (fun j=>[5,4,5,4,5,4][j]?.getD 0)
theorem hit133 : pass 6 16 29 57 route133=true:=by decide +kernel
def route134:Plan:=rotate 6 57 (fun j=>[4,5,4,5,4,5][j]?.getD 0)
theorem hit134 : pass 6 17 26 57 route134=true:=by decide +kernel
def route135:Plan:=rotate 6 58 (fun j=>[4,5,5,4,5,5][j]?.getD 0)
theorem hit135 : pass 6 17 27 58 route135=true:=by decide +kernel
def route136:Plan:=rotate 6 59 (fun j=>[4,5,5,4,5,5][j]?.getD 0)
theorem hit136 : pass 6 17 28 59 route136=true:=by decide +kernel
def route137:Plan:=rotate 6 63 (fun j=>[5,5,5,5,5,5][j]?.getD 0)
theorem hit137 : pass 6 17 33 63 route137=true:=by decide +kernel
def route138:Plan:=rotate 6 62 (fun j=>[5,5,5,5,5,5][j]?.getD 0)
theorem hit138 : pass 6 18 29 62 route138=true:=by decide +kernel
def route139:Plan:=rotate 6 63 (fun j=>[5,5,5,5,5,5][j]?.getD 0)
theorem hit139 : pass 6 18 30 63 route139=true:=by decide +kernel
def route140:Plan:=rotate 6 63 (fun j=>[5,5,5,5,5,5][j]?.getD 0)
theorem hit140 : pass 6 19 28 63 route140=true:=by decide +kernel
def route141:Plan:=rotate 6 64 (fun j=>[5,7,5,5,7,5][j]?.getD 0)
theorem hit141 : pass 6 19 29 64 route141=true:=by decide +kernel
def route142:Plan:=rotate 6 65 (fun j=>[7,5,5,4,6,7][j]?.getD 0)
theorem hit142 : pass 6 19 30 65 route142=true:=by decide +kernel
def route143:Plan:=rotate 6 67 (fun j=>[5,6,7,5,5,6][j]?.getD 0)
theorem hit143 : pass 6 19 32 67 route143=true:=by decide +kernel
def route144:Plan:=rotate 6 68 (fun j=>[5,5,6,5,5,6][j]?.getD 0)
theorem hit144 : pass 6 20 31 68 route144=true:=by decide +kernel
def route145:Plan:=rotate 6 69 (fun j=>[5,6,6,6,6,5][j]?.getD 0)
theorem hit145 : pass 6 20 32 69 route145=true:=by decide +kernel
def route146:Plan:=rotate 6 70 (fun j=>[5,7,6,5,7,6][j]?.getD 0)
theorem hit146 : pass 6 20 33 70 route146=true:=by decide +kernel
def route147:Plan:=rotate 6 71 (fun j=>[6,6,6,5,7,7][j]?.getD 0)
theorem hit147 : pass 6 20 34 71 route147=true:=by decide +kernel
def route148:Plan:=rotate 6 69 (fun j=>[5,6,6,6,6,5][j]?.getD 0)
theorem hit148 : pass 6 21 30 69 route148=true:=by decide +kernel
def route149:Plan:=rotate 6 70 (fun j=>[5,7,6,5,7,6][j]?.getD 0)
theorem hit149 : pass 6 21 31 70 route149=true:=by decide +kernel
def route150:Plan:=rotate 6 74 (fun j=>[6,6,7,6,6,7][j]?.getD 0)
theorem hit150 : pass 6 21 35 74 route150=true:=by decide +kernel
def route151:Plan:=rotate 6 75 (fun j=>[6,6,6,6,6,6][j]?.getD 0)
theorem hit151 : pass 6 21 36 75 route151=true:=by decide +kernel
def route152:Plan:=rotate 6 74 (fun j=>[6,7,9,6,7,9][j]?.getD 0)
theorem hit152 : pass 6 22 33 74 route152=true:=by decide +kernel
def route153:Plan:=rotate 6 75 (fun j=>[6,5,6,5,6,5][j]?.getD 0)
theorem hit153 : pass 6 22 34 75 route153=true:=by decide +kernel
def route154:Plan:=rotate 6 76 (fun j=>[6,8,7,6,8,7][j]?.getD 0)
theorem hit154 : pass 6 22 35 76 route154=true:=by decide +kernel
def route155:Plan:=rotate 6 77 (fun j=>[8,7,6,5,7,8][j]?.getD 0)
theorem hit155 : pass 6 22 36 77 route155=true:=by decide +kernel
def route156:Plan:=rotate 6 75 (fun j=>[6,6,7,6,7,5][j]?.getD 0)
theorem hit156 : pass 6 23 32 75 route156=true:=by decide +kernel
def route157:Plan:=rotate 6 76 (fun j=>[6,9,9,6,9,9][j]?.getD 0)
theorem hit157 : pass 6 23 33 76 route157=true:=by decide +kernel
def route158:Plan:=rotate 6 80 (fun j=>[6,7,8,6,7,8][j]?.getD 0)
theorem hit158 : pass 6 23 37 80 route158=true:=by decide +kernel
def route159:Plan:=rotate 6 81 (fun j=>[6,7,7,7,7,6][j]?.getD 0)
theorem hit159 : pass 6 23 38 81 route159=true:=by decide +kernel
def route160:Plan:=rotate 6 82 (fun j=>[6,8,7,6,8,7][j]?.getD 0)
theorem hit160 : pass 6 23 39 82 route160=true:=by decide +kernel
def route161:Plan:=rotate 6 80 (fun j=>[6,7,9,6,7,9][j]?.getD 0)
theorem hit161 : pass 6 24 35 80 route161=true:=by decide +kernel
def route162:Plan:=rotate 6 81 (fun j=>[6,5,6,5,6,5][j]?.getD 0)
theorem hit162 : pass 6 24 36 81 route162=true:=by decide +kernel
def route163:Plan:=rotate 6 82 (fun j=>[5,8,7,5,8,7][j]?.getD 0)
theorem hit163 : pass 6 24 37 82 route163=true:=by decide +kernel
def route164:Plan:=rotate 6 87 (fun j=>[8,6,8,6,8,6][j]?.getD 0)
theorem hit164 : pass 6 24 42 87 route164=true:=by decide +kernel
def route165:Plan:=rotate 6 81 (fun j=>[6,5,6,5,6,5][j]?.getD 0)
theorem hit165 : pass 6 25 34 81 route165=true:=by decide +kernel
def route166:Plan:=rotate 6 83 (fun j=>[6,7,7,7,7,7][j]?.getD 0)
theorem hit166 : pass 6 25 35 83 route166=true:=by decide +kernel
def route167:Plan:=rotate 6 85 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit167 : pass 6 25 37 85 route167=true:=by decide +kernel
def route168:Plan:=rotate 6 86 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit168 : pass 6 25 38 86 route168=true:=by decide +kernel
def route169:Plan:=rotate 6 87 (fun j=>[7,6,7,6,7,6][j]?.getD 0)
theorem hit169 : pass 6 25 40 87 route169=true:=by decide +kernel
def route170:Plan:=rotate 6 88 (fun j=>[7,9,9,7,9,9][j]?.getD 0)
theorem hit170 : pass 6 25 41 88 route170=true:=by decide +kernel
def route171:Plan:=rotate 6 86 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit171 : pass 6 26 36 86 route171=true:=by decide +kernel
def route172:Plan:=rotate 6 87 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit172 : pass 6 26 37 87 route172=true:=by decide +kernel
def route173:Plan:=rotate 6 88 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit173 : pass 6 26 38 88 route173=true:=by decide +kernel
def route174:Plan:=rotate 6 89 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit174 : pass 6 26 39 89 route174=true:=by decide +kernel
def route175:Plan:=rotate 6 88 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit175 : pass 6 27 36 88 route175=true:=by decide +kernel
def route176:Plan:=rotate 6 89 (fun j=>[7,7,7,7,7,7][j]?.getD 0)
theorem hit176 : pass 6 27 37 89 route176=true:=by decide +kernel
def route177:Plan:=rotate 6 91 (fun j=>[7,8,9,7,7,8][j]?.getD 0)
theorem hit177 : pass 6 27 39 91 route177=true:=by decide +kernel
def route178:Plan:=rotate 6 92 (fun j=>[7,7,8,7,7,8][j]?.getD 0)
theorem hit178 : pass 6 27 40 92 route178=true:=by decide +kernel
def route179:Plan:=rotate 6 93 (fun j=>[7,8,7,8,7,8][j]?.getD 0)
theorem hit179 : pass 6 27 41 93 route179=true:=by decide +kernel
def route180:Plan:=rotate 6 94 (fun j=>[7,8,8,7,8,8][j]?.getD 0)
theorem hit180 : pass 6 27 42 94 route180=true:=by decide +kernel
def route181:Plan:=rotate 6 95 (fun j=>[7,8,8,8,8,8][j]?.getD 0)
theorem hit181 : pass 6 27 43 95 route181=true:=by decide +kernel
def route182:Plan:=rotate 6 91 (fun j=>[7,7,7,7,7,8][j]?.getD 0)
theorem hit182 : pass 6 28 37 91 route182=true:=by decide +kernel
def route183:Plan:=rotate 6 92 (fun j=>[7,7,8,7,7,8][j]?.getD 0)
theorem hit183 : pass 6 28 38 92 route183=true:=by decide +kernel
def route184:Plan:=rotate 6 93 (fun j=>[7,8,7,8,7,8][j]?.getD 0)
theorem hit184 : pass 6 28 39 93 route184=true:=by decide +kernel
def route185:Plan:=rotate 6 94 (fun j=>[7,8,8,7,8,8][j]?.getD 0)
theorem hit185 : pass 6 28 40 94 route185=true:=by decide +kernel
def route186:Plan:=rotate 6 95 (fun j=>[7,8,8,7,8,8][j]?.getD 0)
theorem hit186 : pass 6 28 41 95 route186=true:=by decide +kernel
def route187:Plan:=rotate 6 97 (fun j=>[8,9,10,8,8,8][j]?.getD 0)
theorem hit187 : pass 6 28 43 97 route187=true:=by decide +kernel
def route188:Plan:=rotate 6 98 (fun j=>[8,8,8,8,8,8][j]?.getD 0)
theorem hit188 : pass 6 28 44 98 route188=true:=by decide +kernel
def route189:Plan:=rotate 6 99 (fun j=>[8,8,8,8,8,8][j]?.getD 0)
theorem hit189 : pass 6 28 45 99 route189=true:=by decide +kernel
def route190:Plan:=rotate 6 94 (fun j=>[7,8,8,7,8,8][j]?.getD 0)
theorem hit190 : pass 6 29 38 94 route190=true:=by decide +kernel
def route191:Plan:=rotate 6 95 (fun j=>[7,8,8,8,8,8][j]?.getD 0)
theorem hit191 : pass 6 29 39 95 route191=true:=by decide +kernel
def route192:Plan:=rotate 6 97 (fun j=>[8,10,12,8,8,8][j]?.getD 0)
theorem hit192 : pass 6 29 41 97 route192=true:=by decide +kernel
def route193:Plan:=rotate 6 98 (fun j=>[8,8,8,8,8,8][j]?.getD 0)
theorem hit193 : pass 6 29 42 98 route193=true:=by decide +kernel
def route194:Plan:=rotate 6 99 (fun j=>[8,8,8,8,8,8][j]?.getD 0)
theorem hit194 : pass 6 29 43 99 route194=true:=by decide +kernel
def route195:Plan:=rotate 6 100 (fun j=>[8,9,8,8,9,8][j]?.getD 0)
theorem hit195 : pass 6 29 44 100 route195=true:=by decide +kernel
def route196:Plan:=rotate 6 101 (fun j=>[8,8,8,7,8,8][j]?.getD 0)
theorem hit196 : pass 6 29 45 101 route196=true:=by decide +kernel
def route197:Plan:=rotate 6 103 (fun j=>[8,9,10,8,8,9][j]?.getD 0)
theorem hit197 : pass 6 29 47 103 route197=true:=by decide +kernel
def route198:Plan:=rotate 6 97 (fun j=>[8,9,10,8,8,8][j]?.getD 0)
theorem hit198 : pass 6 30 39 97 route198=true:=by decide +kernel
def route199:Plan:=rotate 6 98 (fun j=>[8,8,8,8,8,8][j]?.getD 0)
theorem hit199 : pass 6 30 40 98 route199=true:=by decide +kernel
def route200:Plan:=rotate 6 99 (fun j=>[8,8,8,8,8,8][j]?.getD 0)
theorem hit200 : pass 6 30 41 99 route200=true:=by decide +kernel
def route201:Plan:=rotate 6 100 (fun j=>[8,9,8,8,9,8][j]?.getD 0)
theorem hit201 : pass 6 30 42 100 route201=true:=by decide +kernel
def route202:Plan:=rotate 6 101 (fun j=>[8,8,8,6,7,8][j]?.getD 0)
theorem hit202 : pass 6 30 43 101 route202=true:=by decide +kernel
def route203:Plan:=rotate 6 103 (fun j=>[8,10,12,8,8,9][j]?.getD 0)
theorem hit203 : pass 6 30 45 103 route203=true:=by decide +kernel
def route204:Plan:=rotate 6 104 (fun j=>[8,8,9,8,8,9][j]?.getD 0)
theorem hit204 : pass 6 30 46 104 route204=true:=by decide +kernel
def route205:Plan:=rotate 6 105 (fun j=>[8,9,9,9,9,8][j]?.getD 0)
theorem hit205 : pass 6 30 47 105 route205=true:=by decide +kernel
def route206:Plan:=rotate 6 106 (fun j=>[8,9,9,8,9,9][j]?.getD 0)
theorem hit206 : pass 6 30 48 106 route206=true:=by decide +kernel
def route207:Plan:=rotate 6 107 (fun j=>[9,9,9,7,9,10][j]?.getD 0)
theorem hit207 : pass 6 30 49 107 route207=true:=by decide +kernel
def route208:Plan:=rotate 6 101 (fun j=>[8,8,8,7,8,9][j]?.getD 0)
theorem hit208 : pass 6 31 41 101 route208=true:=by decide +kernel
def route209:Plan:=rotate 6 103 (fun j=>[8,10,12,8,8,9][j]?.getD 0)
theorem hit209 : pass 6 31 43 103 route209=true:=by decide +kernel
def route210:Plan:=rotate 6 104 (fun j=>[8,8,9,8,8,9][j]?.getD 0)
theorem hit210 : pass 6 31 44 104 route210=true:=by decide +kernel
def route211:Plan:=rotate 6 105 (fun j=>[8,9,9,9,9,8][j]?.getD 0)
theorem hit211 : pass 6 31 45 105 route211=true:=by decide +kernel
def route212:Plan:=rotate 6 106 (fun j=>[8,10,9,8,10,9][j]?.getD 0)
theorem hit212 : pass 6 31 46 106 route212=true:=by decide +kernel
def route213:Plan:=rotate 6 107 (fun j=>[9,9,9,6,8,9][j]?.getD 0)
theorem hit213 : pass 6 31 47 107 route213=true:=by decide +kernel
def route214:Plan:=rotate 6 109 (fun j=>[8,10,12,9,9,9][j]?.getD 0)
theorem hit214 : pass 6 31 49 109 route214=true:=by decide +kernel
def route215:Plan:=rotate 6 110 (fun j=>[9,9,10,9,9,10][j]?.getD 0)
theorem hit215 : pass 6 31 50 110 route215=true:=by decide +kernel
def route216:Plan:=rotate 6 111 (fun j=>[9,9,9,9,9,9][j]?.getD 0)
theorem hit216 : pass 6 31 51 111 route216=true:=by decide +kernel
def route217:Plan:=rotate 6 104 (fun j=>[8,8,9,8,8,9][j]?.getD 0)
theorem hit217 : pass 6 32 42 104 route217=true:=by decide +kernel
def route218:Plan:=rotate 6 105 (fun j=>[8,9,8,9,8,9][j]?.getD 0)
theorem hit218 : pass 6 32 43 105 route218=true:=by decide +kernel
def route219:Plan:=rotate 6 106 (fun j=>[8,10,9,8,10,9][j]?.getD 0)
theorem hit219 : pass 6 32 44 106 route219=true:=by decide +kernel
def route220:Plan:=rotate 6 107 (fun j=>[9,9,9,5,7,8][j]?.getD 0)
theorem hit220 : pass 6 32 45 107 route220=true:=by decide +kernel
def route221:Plan:=rotate 6 109 (fun j=>[7,10,13,10,9,8][j]?.getD 0)
theorem hit221 : pass 6 32 47 109 route221=true:=by decide +kernel
def route222:Plan:=rotate 6 110 (fun j=>[9,9,10,9,9,10][j]?.getD 0)
theorem hit222 : pass 6 32 48 110 route222=true:=by decide +kernel
def route223:Plan:=rotate 6 111 (fun j=>[9,9,9,9,9,9][j]?.getD 0)
theorem hit223 : pass 6 32 49 111 route223=true:=by decide +kernel
def route224:Plan:=rotate 6 112 (fun j=>[9,11,10,9,11,10][j]?.getD 0)
theorem hit224 : pass 6 32 50 112 route224=true:=by decide +kernel
def route225:Plan:=rotate 6 113 (fun j=>[9,9,9,7,8,9][j]?.getD 0)
theorem hit225 : pass 6 32 51 113 route225=true:=by decide +kernel
def route226:Plan:=rotate 6 107 (fun j=>[8,9,9,7,8,9][j]?.getD 0)
theorem hit226 : pass 6 33 43 107 route226=true:=by decide +kernel
def route227:Plan:=rotate 6 109 (fun j=>[8,11,14,10,9,9][j]?.getD 0)
theorem hit227 : pass 6 33 45 109 route227=true:=by decide +kernel
def route228:Plan:=rotate 6 110 (fun j=>[9,9,10,9,9,10][j]?.getD 0)
theorem hit228 : pass 6 33 46 110 route228=true:=by decide +kernel
def route229:Plan:=rotate 6 111 (fun j=>[9,9,9,9,9,9][j]?.getD 0)
theorem hit229 : pass 6 33 47 111 route229=true:=by decide +kernel
def route230:Plan:=rotate 6 112 (fun j=>[9,11,10,9,11,10][j]?.getD 0)
theorem hit230 : pass 6 33 48 112 route230=true:=by decide +kernel
def route231:Plan:=rotate 6 113 (fun j=>[11,11,9,6,8,10][j]?.getD 0)
theorem hit231 : pass 6 33 49 113 route231=true:=by decide +kernel
def route232:Plan:=rotate 6 115 (fun j=>[9,11,13,10,9,10][j]?.getD 0)
theorem hit232 : pass 6 33 51 115 route232=true:=by decide +kernel
def route233:Plan:=rotate 6 116 (fun j=>[9,10,11,9,10,11][j]?.getD 0)
theorem hit233 : pass 6 33 52 116 route233=true:=by decide +kernel
def route234:Plan:=rotate 6 117 (fun j=>[9,10,10,10,10,9][j]?.getD 0)
theorem hit234 : pass 6 33 53 117 route234=true:=by decide +kernel
def route235:Plan:=rotate 6 111 (fun j=>[9,9,9,9,9,9][j]?.getD 0)
theorem hit235 : pass 6 34 45 111 route235=true:=by decide +kernel
def route236:Plan:=rotate 6 112 (fun j=>[9,11,10,9,11,10][j]?.getD 0)
theorem hit236 : pass 6 34 46 112 route236=true:=by decide +kernel
def route237:Plan:=rotate 6 113 (fun j=>[10,9,9,5,7,9][j]?.getD 0)
theorem hit237 : pass 6 34 47 113 route237=true:=by decide +kernel
def route238:Plan:=rotate 6 115 (fun j=>[8,11,14,11,9,8][j]?.getD 0)
theorem hit238 : pass 6 34 49 115 route238=true:=by decide +kernel
def route239:Plan:=rotate 6 116 (fun j=>[8,9,11,8,9,11][j]?.getD 0)
theorem hit239 : pass 6 34 50 116 route239=true:=by decide +kernel
def route240:Plan:=rotate 6 117 (fun j=>[9,8,9,8,9,8][j]?.getD 0)
theorem hit240 : pass 6 34 51 117 route240=true:=by decide +kernel
def route241:Plan:=rotate 6 118 (fun j=>[9,11,10,9,11,10][j]?.getD 0)
theorem hit241 : pass 6 34 52 118 route241=true:=by decide +kernel
def route242:Plan:=rotate 6 119 (fun j=>[11,11,9,7,9,10][j]?.getD 0)
theorem hit242 : pass 6 34 53 119 route242=true:=by decide +kernel
def route243:Plan:=rotate 6 112 (fun j=>[9,9,9,9,9,9][j]?.getD 0)
theorem hit243 : pass 6 35 44 112 route243=true:=by decide +kernel
def route244:Plan:=rotate 6 115 (fun j=>[7,11,15,11,9,8][j]?.getD 0)
theorem hit244 : pass 6 35 47 115 route244=true:=by decide +kernel
def route245:Plan:=rotate 6 116 (fun j=>[9,10,12,9,10,12][j]?.getD 0)
theorem hit245 : pass 6 35 48 116 route245=true:=by decide +kernel
def route246:Plan:=rotate 6 117 (fun j=>[9,8,9,8,9,8][j]?.getD 0)
theorem hit246 : pass 6 35 49 117 route246=true:=by decide +kernel
def route247:Plan:=rotate 6 118 (fun j=>[11,13,13,11,13,13][j]?.getD 0)
theorem hit247 : pass 6 35 50 118 route247=true:=by decide +kernel
def route248:Plan:=rotate 6 123 (fun j=>[10,9,10,9,10,9][j]?.getD 0)
theorem hit248 : pass 6 35 55 123 route248=true:=by decide +kernel
def route249:Plan:=rotate 6 124 (fun j=>[10,12,12,10,12,12][j]?.getD 0)
theorem hit249 : pass 6 35 56 124 route249=true:=by decide +kernel
def route250:Plan:=rotate 6 115 (fun j=>[9,11,13,9,9,10][j]?.getD 0)
theorem hit250 : pass 6 36 45 115 route250=true:=by decide +kernel
def route251:Plan:=rotate 6 117 (fun j=>[9,10,10,10,10,9][j]?.getD 0)
theorem hit251 : pass 6 36 47 117 route251=true:=by decide +kernel
def route252:Plan:=rotate 6 118 (fun j=>[9,11,10,9,11,10][j]?.getD 0)
theorem hit252 : pass 6 36 48 118 route252=true:=by decide +kernel
def route253:Plan:=rotate 6 122 (fun j=>[10,10,10,10,10,10][j]?.getD 0)
theorem hit253 : pass 6 36 51 122 route253=true:=by decide +kernel
def route254:Plan:=rotate 6 123 (fun j=>[10,10,10,10,10,10][j]?.getD 0)
theorem hit254 : pass 6 36 52 123 route254=true:=by decide +kernel
def route255:Plan:=rotate 6 124 (fun j=>[10,10,10,10,10,10][j]?.getD 0)
theorem hit255 : pass 6 36 53 124 route255=true:=by decide +kernel
def route256:Plan:=rotate 6 125 (fun j=>[10,10,10,10,10,10][j]?.getD 0)
theorem hit256 : pass 6 36 54 125 route256=true:=by decide +kernel
def route257:Plan:=rotate 6 118 (fun j=>[9,10,10,9,10,10][j]?.getD 0)
theorem hit257 : pass 6 37 46 118 route257=true:=by decide +kernel
def route258:Plan:=rotate 6 119 (fun j=>[9,10,10,5,7,9][j]?.getD 0)
theorem hit258 : pass 6 37 47 119 route258=true:=by decide +kernel
def route259:Plan:=rotate 6 121 (fun j=>[8,12,16,12,10,9][j]?.getD 0)
theorem hit259 : pass 6 37 49 121 route259=true:=by decide +kernel
def route260:Plan:=rotate 6 122 (fun j=>[9,10,12,9,10,12][j]?.getD 0)
theorem hit260 : pass 6 37 50 122 route260=true:=by decide +kernel
def route261:Plan:=rotate 6 124 (fun j=>[10,10,10,10,10,10][j]?.getD 0)
theorem hit261 : pass 6 37 51 124 route261=true:=by decide +kernel
def route262:Plan:=rotate 6 125 (fun j=>[10,10,10,10,10,10][j]?.getD 0)
theorem hit262 : pass 6 37 52 125 route262=true:=by decide +kernel
def route263:Plan:=rotate 6 127 (fun j=>[10,11,12,10,10,11][j]?.getD 0)
theorem hit263 : pass 6 37 54 127 route263=true:=by decide +kernel
def route264:Plan:=rotate 6 128 (fun j=>[10,10,11,10,10,11][j]?.getD 0)
theorem hit264 : pass 6 37 55 128 route264=true:=by decide +kernel
def route265:Plan:=rotate 6 129 (fun j=>[10,11,10,11,10,11][j]?.getD 0)
theorem hit265 : pass 6 37 56 129 route265=true:=by decide +kernel
def route266:Plan:=rotate 6 130 (fun j=>[10,11,11,10,11,11][j]?.getD 0)
theorem hit266 : pass 6 37 57 130 route266=true:=by decide +kernel
def route267:Plan:=rotate 6 121 (fun j=>[10,13,16,10,10,10][j]?.getD 0)
theorem hit267 : pass 6 38 47 121 route267=true:=by decide +kernel
def route268:Plan:=rotate 6 122 (fun j=>[10,10,11,10,10,11][j]?.getD 0)
theorem hit268 : pass 6 38 48 122 route268=true:=by decide +kernel
def route269:Plan:=rotate 6 124 (fun j=>[10,13,13,10,13,13][j]?.getD 0)
theorem hit269 : pass 6 38 50 124 route269=true:=by decide +kernel
def route270:Plan:=rotate 6 127 (fun j=>[10,11,12,10,10,11][j]?.getD 0)
theorem hit270 : pass 6 38 52 127 route270=true:=by decide +kernel
def route271:Plan:=rotate 6 128 (fun j=>[10,10,11,10,10,11][j]?.getD 0)
theorem hit271 : pass 6 38 53 128 route271=true:=by decide +kernel
def route272:Plan:=rotate 6 129 (fun j=>[10,11,10,11,10,11][j]?.getD 0)
theorem hit272 : pass 6 38 54 129 route272=true:=by decide +kernel
def route273:Plan:=rotate 6 130 (fun j=>[10,11,11,10,11,11][j]?.getD 0)
theorem hit273 : pass 6 38 55 130 route273=true:=by decide +kernel
def route274:Plan:=rotate 6 131 (fun j=>[10,11,11,10,11,11][j]?.getD 0)
theorem hit274 : pass 6 38 56 131 route274=true:=by decide +kernel
def route275:Plan:=rotate 6 133 (fun j=>[11,12,13,11,11,11][j]?.getD 0)
theorem hit275 : pass 6 38 58 133 route275=true:=by decide +kernel
def route276:Plan:=rotate 6 134 (fun j=>[11,11,11,11,11,11][j]?.getD 0)
theorem hit276 : pass 6 38 59 134 route276=true:=by decide +kernel
def route277:Plan:=rotate 6 135 (fun j=>[11,11,11,11,11,11][j]?.getD 0)
theorem hit277 : pass 6 38 60 135 route277=true:=by decide +kernel
def route278:Plan:=rotate 6 124 (fun j=>[10,10,10,10,10,10][j]?.getD 0)
theorem hit278 : pass 6 39 48 124 route278=true:=by decide +kernel
def route279:Plan:=rotate 6 125 (fun j=>[10,10,10,5,7,9][j]?.getD 0)
theorem hit279 : pass 6 39 49 125 route279=true:=by decide +kernel
def route280:Plan:=rotate 6 129 (fun j=>[10,11,10,11,10,11][j]?.getD 0)
theorem hit280 : pass 6 39 52 129 route280=true:=by decide +kernel
def route281:Plan:=rotate 6 130 (fun j=>[10,11,11,10,11,11][j]?.getD 0)
theorem hit281 : pass 6 39 53 130 route281=true:=by decide +kernel
def route282:Plan:=rotate 6 131 (fun j=>[10,11,11,11,11,11][j]?.getD 0)
theorem hit282 : pass 6 39 54 131 route282=true:=by decide +kernel
def route283:Plan:=rotate 6 133 (fun j=>[11,12,13,11,11,11][j]?.getD 0)
theorem hit283 : pass 6 39 56 133 route283=true:=by decide +kernel
def route284:Plan:=rotate 6 134 (fun j=>[11,11,11,11,11,11][j]?.getD 0)
theorem hit284 : pass 6 39 57 134 route284=true:=by decide +kernel
def route285:Plan:=rotate 6 135 (fun j=>[11,11,11,11,11,11][j]?.getD 0)
theorem hit285 : pass 6 39 58 135 route285=true:=by decide +kernel
def route286:Plan:=rotate 6 136 (fun j=>[11,12,11,11,12,11][j]?.getD 0)
theorem hit286 : pass 6 39 59 136 route286=true:=by decide +kernel
def route287:Plan:=rotate 6 137 (fun j=>[11,11,11,10,11,11][j]?.getD 0)
theorem hit287 : pass 6 39 60 137 route287=true:=by decide +kernel
def route288:Plan:=rotate 6 139 (fun j=>[11,12,13,11,11,12][j]?.getD 0)
theorem hit288 : pass 6 39 62 139 route288=true:=by decide +kernel
def route289:Plan:=rotate 6 127 (fun j=>[10,13,16,10,10,11][j]?.getD 0)
theorem hit289 : pass 6 40 49 127 route289=true:=by decide +kernel
def route290:Plan:=rotate 6 128 (fun j=>[10,10,11,10,10,11][j]?.getD 0)
theorem hit290 : pass 6 40 50 128 route290=true:=by decide +kernel
def route291:Plan:=rotate 6 129 (fun j=>[10,11,11,11,11,10][j]?.getD 0)
theorem hit291 : pass 6 40 51 129 route291=true:=by decide +kernel
def route292:Plan:=rotate 6 133 (fun j=>[11,12,13,11,11,11][j]?.getD 0)
theorem hit292 : pass 6 40 54 133 route292=true:=by decide +kernel
def route293:Plan:=rotate 6 134 (fun j=>[11,11,11,11,11,11][j]?.getD 0)
theorem hit293 : pass 6 40 55 134 route293=true:=by decide +kernel
def route294:Plan:=rotate 6 135 (fun j=>[11,11,11,11,11,11][j]?.getD 0)
theorem hit294 : pass 6 40 56 135 route294=true:=by decide +kernel
def route295:Plan:=rotate 6 136 (fun j=>[11,12,11,11,12,11][j]?.getD 0)
theorem hit295 : pass 6 40 57 136 route295=true:=by decide +kernel
def route296:Plan:=rotate 6 137 (fun j=>[11,11,11,9,10,11][j]?.getD 0)
theorem hit296 : pass 6 40 58 137 route296=true:=by decide +kernel
def route297:Plan:=rotate 6 139 (fun j=>[11,13,15,12,11,12][j]?.getD 0)
theorem hit297 : pass 6 40 60 139 route297=true:=by decide +kernel
def route298:Plan:=rotate 6 140 (fun j=>[11,11,12,11,11,12][j]?.getD 0)
theorem hit298 : pass 6 40 61 140 route298=true:=by decide +kernel
def route299:Plan:=rotate 6 141 (fun j=>[11,12,11,12,11,12][j]?.getD 0)
theorem hit299 : pass 6 40 62 141 route299=true:=by decide +kernel
def route300:Plan:=rotate 6 142 (fun j=>[11,12,12,11,12,12][j]?.getD 0)
theorem hit300 : pass 6 40 63 142 route300=true:=by decide +kernel
def route301:Plan:=rotate 6 143 (fun j=>[11,12,11,9,11,12][j]?.getD 0)
theorem hit301 : pass 6 40 64 143 route301=true:=by decide +kernel
def route302:Plan:=rotate 7 72 (fun j=>[5,5,5,5,5,5,5][j]?.getD 0)
theorem hit302 : pass 7 17 33 72 route302=true:=by decide +kernel
def route303:Plan:=rotate 7 73 (fun j=>[5,6,5,5,5,5,7][j]?.getD 0)
theorem hit303 : pass 7 18 31 73 route303=true:=by decide +kernel
def route304:Plan:=rotate 7 74 (fun j=>[6,5,6,5,5,5,5][j]?.getD 0)
theorem hit304 : pass 7 18 32 74 route304=true:=by decide +kernel
def route305:Plan:=rotate 7 75 (fun j=>[4,6,5,5,5,5,5][j]?.getD 0)
theorem hit305 : pass 7 18 33 75 route305=true:=by decide +kernel
def route306:Plan:=rotate 7 82 (fun j=>[4,7,6,5,6,7,6][j]?.getD 0)
theorem hit306 : pass 7 20 35 82 route306=true:=by decide +kernel
def route307:Plan:=rotate 7 86 (fun j=>[6,6,6,6,6,6,6][j]?.getD 0)
theorem hit307 : pass 7 20 39 86 route307=true:=by decide +kernel
def route308:Plan:=rotate 7 85 (fun j=>[5,6,7,8,6,6,6][j]?.getD 0)
theorem hit308 : pass 7 21 35 85 route308=true:=by decide +kernel
def route309:Plan:=rotate 7 86 (fun j=>[6,6,6,6,6,6,6][j]?.getD 0)
theorem hit309 : pass 7 21 36 86 route309=true:=by decide +kernel
def route310:Plan:=rotate 7 87 (fun j=>[6,7,6,6,6,6,8][j]?.getD 0)
theorem hit310 : pass 7 21 37 87 route310=true:=by decide +kernel
def route311:Plan:=rotate 7 88 (fun j=>[7,6,7,6,6,6,6][j]?.getD 0)
theorem hit311 : pass 7 21 38 88 route311=true:=by decide +kernel
def route312:Plan:=rotate 7 89 (fun j=>[5,7,6,6,6,6,6][j]?.getD 0)
theorem hit312 : pass 7 21 39 89 route312=true:=by decide +kernel
def route313:Plan:=rotate 7 90 (fun j=>[6,6,6,6,6,7,7][j]?.getD 0)
theorem hit313 : pass 7 22 37 90 route313=true:=by decide +kernel
def route314:Plan:=rotate 7 93 (fun j=>[7,6,6,7,5,5,6][j]?.getD 0)
theorem hit314 : pass 7 23 38 93 route314=true:=by decide +kernel
def route315:Plan:=rotate 7 94 (fun j=>[6,8,7,7,5,5,8][j]?.getD 0)
theorem hit315 : pass 7 23 39 94 route315=true:=by decide +kernel
def route316:Plan:=rotate 7 100 (fun j=>[7,7,7,7,7,7,7][j]?.getD 0)
theorem hit316 : pass 7 23 45 100 route316=true:=by decide +kernel
def route317:Plan:=rotate 7 97 (fun j=>[8,7,7,7,5,7,8][j]?.getD 0)
theorem hit317 : pass 7 24 39 97 route317=true:=by decide +kernel
def route318:Plan:=rotate 7 99 (fun j=>[6,7,8,9,7,7,7][j]?.getD 0)
theorem hit318 : pass 7 24 41 99 route318=true:=by decide +kernel
def route319:Plan:=rotate 7 100 (fun j=>[7,7,7,7,6,6,6][j]?.getD 0)
theorem hit319 : pass 7 24 42 100 route319=true:=by decide +kernel
def route320:Plan:=rotate 7 103 (fun j=>[6,8,7,7,7,7,7][j]?.getD 0)
theorem hit320 : pass 7 24 45 103 route320=true:=by decide +kernel
def route321:Plan:=rotate 7 102 (fun j=>[7,7,7,7,7,7,7][j]?.getD 0)
theorem hit321 : pass 7 25 41 102 route321=true:=by decide +kernel
def route322:Plan:=rotate 7 103 (fun j=>[7,9,7,7,7,7,7][j]?.getD 0)
theorem hit322 : pass 7 25 42 103 route322=true:=by decide +kernel
def route323:Plan:=rotate 7 104 (fun j=>[7,7,7,7,6,8,8][j]?.getD 0)
theorem hit323 : pass 7 25 43 104 route323=true:=by decide +kernel
def route324:Plan:=rotate 7 108 (fun j=>[7,9,8,8,6,6,9][j]?.getD 0)
theorem hit324 : pass 7 26 45 108 route324=true:=by decide +kernel
def route325:Plan:=rotate 7 114 (fun j=>[8,8,8,8,8,8,8][j]?.getD 0)
theorem hit325 : pass 7 26 51 114 route325=true:=by decide +kernel
def route326:Plan:=rotate 7 111 (fun j=>[9,8,8,8,6,8,9][j]?.getD 0)
theorem hit326 : pass 7 27 45 111 route326=true:=by decide +kernel
def route327:Plan:=rotate 7 116 (fun j=>[8,8,8,8,8,8,8][j]?.getD 0)
theorem hit327 : pass 7 28 47 116 route327=true:=by decide +kernel
def route328:Plan:=rotate 7 117 (fun j=>[8,10,8,8,8,9,8][j]?.getD 0)
theorem hit328 : pass 7 28 48 117 route328=true:=by decide +kernel
def route329:Plan:=rotate 7 117 (fun j=>[8,11,11,10,8,8,8][j]?.getD 0)
theorem hit329 : pass 7 29 46 117 route329=true:=by decide +kernel
def route330:Plan:=rotate 7 121 (fun j=>[8,8,8,9,8,8,8][j]?.getD 0)
theorem hit330 : pass 7 30 47 121 route330=true:=by decide +kernel
def route331:Plan:=rotate 7 122 (fun j=>[8,10,9,8,9,8,10][j]?.getD 0)
theorem hit331 : pass 7 30 48 122 route331=true:=by decide +kernel
def route332:Plan:=rotate 7 124 (fun j=>[8,11,11,9,9,10,9][j]?.getD 0)
theorem hit332 : pass 7 30 50 124 route332=true:=by decide +kernel
def route333:Plan:=rotate 7 129 (fun j=>[9,10,9,9,9,9,11][j]?.getD 0)
theorem hit333 : pass 7 31 52 129 route333=true:=by decide +kernel
def route334:Plan:=rotate 7 130 (fun j=>[9,10,11,11,9,11,8][j]?.getD 0)
theorem hit334 : pass 7 31 53 130 route334=true:=by decide +kernel
def route335:Plan:=rotate 7 129 (fun j=>[9,11,9,9,8,7,10][j]?.getD 0)
theorem hit335 : pass 7 32 50 129 route335=true:=by decide +kernel
def route336:Plan:=rotate 7 130 (fun j=>[9,9,11,11,9,10,7][j]?.getD 0)
theorem hit336 : pass 7 32 51 130 route336=true:=by decide +kernel
def route337:Plan:=rotate 7 131 (fun j=>[9,12,12,11,9,10,10][j]?.getD 0)
theorem hit337 : pass 7 32 52 131 route337=true:=by decide +kernel
def route338:Plan:=rotate 7 134 (fun j=>[9,10,11,12,9,9,10][j]?.getD 0)
theorem hit338 : pass 7 33 52 134 route338=true:=by decide +kernel
def route339:Plan:=rotate 7 135 (fun j=>[9,9,9,10,8,8,8][j]?.getD 0)
theorem hit339 : pass 7 33 53 135 route339=true:=by decide +kernel
def route340:Plan:=rotate 7 137 (fun j=>[9,9,10,10,7,9,8][j]?.getD 0)
theorem hit340 : pass 7 33 55 137 route340=true:=by decide +kernel
def route341:Plan:=rotate 7 138 (fun j=>[9,11,10,9,10,10,10][j]?.getD 0)
theorem hit341 : pass 7 34 53 138 route341=true:=by decide +kernel
def route342:Plan:=rotate 7 139 (fun j=>[9,10,10,10,8,9,9][j]?.getD 0)
theorem hit342 : pass 7 34 54 139 route342=true:=by decide +kernel
def route343:Plan:=rotate 7 141 (fun j=>[8,10,12,14,11,10,9][j]?.getD 0)
theorem hit343 : pass 7 35 54 141 route343=true:=by decide +kernel
def route344:Plan:=rotate 7 142 (fun j=>[11,10,10,11,7,8,9][j]?.getD 0)
theorem hit344 : pass 7 35 55 142 route344=true:=by decide +kernel
def route345:Plan:=rotate 7 143 (fun j=>[11,13,11,11,9,9,12][j]?.getD 0)
theorem hit345 : pass 7 35 56 143 route345=true:=by decide +kernel
def route346:Plan:=rotate 7 145 (fun j=>[10,12,11,10,10,10,10][j]?.getD 0)
theorem hit346 : pass 7 36 55 145 route346=true:=by decide +kernel
def route347:Plan:=rotate 7 146 (fun j=>[11,11,10,10,7,9,10][j]?.getD 0)
theorem hit347 : pass 7 36 56 146 route347=true:=by decide +kernel
def route348:Plan:=rotate 7 148 (fun j=>[8,10,12,14,11,10,9][j]?.getD 0)
theorem hit348 : pass 7 36 58 148 route348=true:=by decide +kernel
def route349:Plan:=rotate 7 149 (fun j=>[10,10,10,11,8,8,9][j]?.getD 0)
theorem hit349 : pass 7 36 59 149 route349=true:=by decide +kernel
def route350:Plan:=rotate 7 150 (fun j=>[10,11,11,10,11,10,11][j]?.getD 0)
theorem hit350 : pass 7 37 57 150 route350=true:=by decide +kernel
def route351:Plan:=rotate 7 151 (fun j=>[10,11,11,11,10,11,10][j]?.getD 0)
theorem hit351 : pass 7 37 58 151 route351=true:=by decide +kernel
def route352:Plan:=rotate 7 152 (fun j=>[10,12,11,10,11,11,11][j]?.getD 0)
theorem hit352 : pass 7 37 59 152 route352=true:=by decide +kernel
def route353:Plan:=rotate 7 153 (fun j=>[11,11,11,10,8,10,11][j]?.getD 0)
theorem hit353 : pass 7 37 60 153 route353=true:=by decide +kernel
def route354:Plan:=rotate 7 153 (fun j=>[13,13,11,9,7,10,12][j]?.getD 0)
theorem hit354 : pass 7 38 58 153 route354=true:=by decide +kernel
def route355:Plan:=rotate 7 157 (fun j=>[11,12,11,11,11,11,12][j]?.getD 0)
theorem hit355 : pass 7 38 61 157 route355=true:=by decide +kernel
def route356:Plan:=rotate 7 158 (fun j=>[11,11,11,11,11,11,11][j]?.getD 0)
theorem hit356 : pass 7 38 62 158 route356=true:=by decide +kernel
def route357:Plan:=rotate 7 157 (fun j=>[11,12,11,11,11,11,13][j]?.getD 0)
theorem hit357 : pass 7 39 59 157 route357=true:=by decide +kernel
def route358:Plan:=rotate 7 158 (fun j=>[11,11,12,12,11,11,10][j]?.getD 0)
theorem hit358 : pass 7 39 60 158 route358=true:=by decide +kernel
def route359:Plan:=rotate 7 159 (fun j=>[11,14,14,13,11,11,11][j]?.getD 0)
theorem hit359 : pass 7 39 61 159 route359=true:=by decide +kernel
def route360:Plan:=rotate 7 160 (fun j=>[12,12,11,10,8,10,11][j]?.getD 0)
theorem hit360 : pass 7 39 62 160 route360=true:=by decide +kernel
def route361:Plan:=rotate 7 162 (fun j=>[11,12,13,14,11,11,12][j]?.getD 0)
theorem hit361 : pass 7 40 61 162 route361=true:=by decide +kernel
def route362:Plan:=rotate 7 163 (fun j=>[11,11,11,12,11,11,11][j]?.getD 0)
theorem hit362 : pass 7 40 62 163 route362=true:=by decide +kernel
def route363:Plan:=rotate 7 164 (fun j=>[11,12,12,11,12,11,13][j]?.getD 0)
theorem hit363 : pass 7 40 63 164 route363=true:=by decide +kernel
def route364:Plan:=rotate 7 165 (fun j=>[11,12,13,12,11,12,10][j]?.getD 0)
theorem hit364 : pass 7 40 64 165 route364=true:=by decide +kernel
def route365:Plan:=rotate 7 166 (fun j=>[11,13,13,11,12,13,13][j]?.getD 0)
theorem hit365 : pass 7 40 65 166 route365=true:=by decide +kernel
def route366:Plan:=rotate 8 146 (fun j=>[9,9,9,9,9,9,9,9][j]?.getD 0)
theorem hit366 : pass 8 29 59 146 route366=true:=by decide +kernel
def route367:Plan:=rotate 8 162 (fun j=>[10,10,10,10,10,10,10,10][j]?.getD 0)
theorem hit367 : pass 8 32 65 162 route367=true:=by decide +kernel
def route368:Plan:=rotate 8 164 (fun j=>[10,10,10,10,10,10,10,10][j]?.getD 0)
theorem hit368 : pass 8 32 67 164 route368=true:=by decide +kernel
def route369:Plan:=rotate 8 171 (fun j=>[10,11,12,10,11,11,10,11][j]?.getD 0)
theorem hit369 : pass 8 34 67 171 route369=true:=by decide +kernel
def route370:Plan:=rotate 8 186 (fun j=>[11,11,11,12,12,11,11,11][j]?.getD 0)
theorem hit370 : pass 8 37 72 186 route370=true:=by decide +kernel
def route371:Plan:=rotate 8 187 (fun j=>[11,12,13,11,12,12,11,12][j]?.getD 0)
theorem hit371 : pass 8 37 73 187 route371=true:=by decide +kernel
def route372:Plan:=rotate 8 188 (fun j=>[11,12,12,12,12,12,12,11][j]?.getD 0)
theorem hit372 : pass 8 37 74 188 route372=true:=by decide +kernel
def route373:Plan:=rotate 8 202 (fun j=>[12,12,12,13,13,12,12,12][j]?.getD 0)
theorem hit373 : pass 8 40 78 202 route373=true:=by decide +kernel
def route374:Plan:=rotate 8 203 (fun j=>[12,13,14,12,13,13,12,13][j]?.getD 0)
theorem hit374 : pass 8 40 79 203 route374=true:=by decide +kernel
def route375:Plan:=rotate 8 204 (fun j=>[12,13,13,13,13,13,13,12][j]?.getD 0)
theorem hit375 : pass 8 40 80 204 route375=true:=by decide +kernel
#print axioms hit375
end RectangularH3.U2Jan.Num120
