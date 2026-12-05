import CollatzUnitWords

namespace CollatzUnitWordTable
open CollatzUnitWords
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000

private theorem s7776_511 : Covers 511 7776 := word 511 7776 "DDDDIICOHOOOOHCOHOHHHHIIIII" (by decide +kernel)
private theorem s15552_4399 : Covers 4399 15552 := word 4399 15552 "DDICOOOHHICOHHOOOHHIDIIII" (by decide +kernel)
private theorem s15552_12175 : Covers 12175 15552 := word 12175 15552 "ODDIIII" (by decide +kernel)
private theorem s7776_4399 : Covers 4399 7776 := two 4399 7776 s15552_4399 s15552_12175
private theorem s3888_511 : Covers 511 3888 := two 511 3888 s7776_511 s7776_4399
private theorem s15552_1807 : Covers 1807 15552 := word 1807 15552 "ODDIIII" (by decide +kernel)
private theorem s15552_9583 : Covers 9583 15552 := word 9583 15552 "DDICOOOHHICOHHOOOHHIDIIII" (by decide +kernel)
private theorem s7776_1807 : Covers 1807 7776 := two 1807 7776 s15552_1807 s15552_9583
private theorem s15552_5695 : Covers 5695 15552 := word 5695 15552 "OODDDDICOOOOOHHIDIIIICOHHOHHIDIIDIIDDDIDIIDIICOHOHHHHHOOHHI" (by decide +kernel)
private theorem s31104_13471 : Covers 13471 31104 := word 13471 31104 "DDICOOOHHICOHHOOOOHHIDIIIII" (by decide +kernel)
private theorem s31104_29023 : Covers 29023 31104 := word 29023 31104 "OOOHODDIIIII" (by decide +kernel)
private theorem s15552_13471 : Covers 13471 15552 := two 13471 15552 s31104_13471 s31104_29023
private theorem s7776_5695 : Covers 5695 7776 := two 5695 7776 s15552_5695 s15552_13471
private theorem s3888_1807 : Covers 1807 3888 := two 1807 3888 s7776_1807 s7776_5695
private theorem s11664_3103 : Covers 3103 11664 := word 3103 11664 "DDDDDICOOOOOOOOHHIDIIIIIIICOHHOOOOHHIDIIIIICOHHOOHHOHHI" (by decide +kernel)
private theorem s11664_6991 : Covers 6991 11664 := word 6991 11664 "DDDICOOOOOOHHIDIIIIICOHHOOHHOHHI" (by decide +kernel)
private theorem s11664_10879 : Covers 10879 11664 := word 10879 11664 "DICOOOOHHOHHI" (by decide +kernel)
private theorem s3888_3103 : Covers 3103 3888 := three 3103 3888 s11664_3103 s11664_6991 s11664_10879
theorem s1296_511 : Covers 511 1296 := three 511 1296 s3888_511 s3888_1807 s3888_3103
private theorem s324_31 : Covers 31 324 := word 31 324 "DDDIDIDDICOOOHOHHHHIDDIDICOOHHIDIDICOOHHHHHHII" (by decide +kernel)
private theorem s324_139 : Covers 139 324 := word 139 324 "DDDIDIICOHOHCOHHIDDIDICOOHHIDIDICOOHHHHHHII" (by decide +kernel)
private theorem s324_247 : Covers 247 324 := word 247 324 "COOH" (by decide +kernel)
private theorem s108_31 : Covers 31 108 := three 31 108 s324_31 s324_139 s324_247
private theorem s432_67 : Covers 67 432 := word 67 432 "OOH" (by decide +kernel)
private theorem s432_283 : Covers 283 432 := word 283 432 "OOH" (by decide +kernel)
private theorem s216_67 : Covers 67 216 := two 67 216 s432_67 s432_283
private theorem s432_175 : Covers 175 432 := word 175 432 "OOH" (by decide +kernel)
private theorem s432_391 : Covers 391 432 := word 391 432 "OOH" (by decide +kernel)
private theorem s216_175 : Covers 175 216 := two 175 216 s432_175 s432_391
private theorem s108_67 : Covers 67 108 := two 67 108 s216_67 s216_175
private theorem s432_103 : Covers 103 432 := word 103 432 "OOH" (by decide +kernel)
private theorem s432_319 : Covers 319 432 := word 319 432 "OOH" (by decide +kernel)
private theorem s216_103 : Covers 103 216 := two 103 216 s432_103 s432_319
private theorem s432_211 : Covers 211 432 := word 211 432 "OOH" (by decide +kernel)
private theorem s432_427 : Covers 427 432 := word 427 432 "OOH" (by decide +kernel)
private theorem s216_211 : Covers 211 216 := two 211 216 s432_211 s432_427
private theorem s108_103 : Covers 103 108 := two 103 108 s216_103 s216_211
theorem s36_31 : Covers 31 36 := three 31 36 s108_31 s108_67 s108_103
private theorem s864_7 : Covers 7 864 := word 7 864 "DDICODDICOOOHHHCOHHHHICODDIDIIIIDIIICOHHHHOHHI" (by decide +kernel)
private theorem s864_439 : Covers 439 864 := word 439 864 "DDIII" (by decide +kernel)
private theorem s432_7 : Covers 7 432 := two 7 432 s864_7 s864_439
private theorem s432_151 : Covers 151 432 := word 151 432 "COH" (by decide +kernel)
private theorem s864_295 : Covers 295 864 := word 295 864 "DDDDDICOOOOOOOOHHIDIIIIIIICOHHOOOOHHIDIIIIICOHHOOHHIDIII" (by decide +kernel)
private theorem s864_727 : Covers 727 864 := word 727 864 "DDIII" (by decide +kernel)
private theorem s432_295 : Covers 295 432 := two 295 432 s864_295 s864_727
theorem s144_7 : Covers 7 144 := three 7 144 s432_7 s432_151 s432_295
theorem s944784_896479 : Covers 896479 944784 := word 896479 944784 "DDIDDDDIDIIDIICOHOHHHHIIIDDICOOOHHOOOHHOOHHOHHI" (by decide +kernel)
theorem s2834352_1211407 : Covers 1211407 2834352 := word 1211407 2834352 "ODDIICOHCOHCOOOHHHOOHHHHH" (by decide +kernel)
end CollatzUnitWordTable
