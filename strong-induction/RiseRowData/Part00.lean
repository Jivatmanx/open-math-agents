import CollatzRiseRows

namespace CollatzRiseRowTable
open CollatzRiseRows
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000

private theorem s1296_79 : Covers 79 1296 := word 79 1296 "DDDDICOOOOOHHIDIIIIDICOOHOOHHICOHOHHHHIIII" (by decide +kernel)
private theorem s1296_511 : Covers 511 1296 := first_hole
private theorem s3888_943 : Covers 943 3888 := word 943 3888 "COOHOOHHI" (by decide +kernel)
private theorem s3888_2239 : Covers 2239 3888 := second_hole
private theorem s3888_3535 : Covers 3535 3888 := word 3535 3888 "DDDICOOOOHCOHHOHHIDIDDIDDIIDIIICOHHHHOOHHOHHI" (by decide +kernel)
private theorem s1296_943 : Covers 943 1296 := three 943 1296 s3888_943 s3888_2239 s3888_3535
private theorem s432_79 : Covers 79 432 := three 79 432 s1296_79 s1296_511 s1296_943
private theorem s1296_223 : Covers 223 1296 := word 223 1296 "DDIDICOOHHOHHI" (by decide +kernel)
private theorem s5184_655 : Covers 655 5184 := word 655 5184 "ODDIIII" (by decide +kernel)
private theorem s15552_3247 : Covers 3247 15552 := word 3247 15552 "DDIDIICOHOHOOHHI" (by decide +kernel)
private theorem s139968_8431 : Covers 8431 139968 := word 8431 139968 "CODDIDIICOHOHOOHHHOOHHI" (by decide +kernel)
private theorem s139968_55087 : Covers 55087 139968 := word 55087 139968 "DDDDIIIDDDIDICOOHHOOHHICOHHHHOHHI" (by decide +kernel)
private theorem s139968_101743 : Covers 101743 139968 := word 101743 139968 "DDDICOOOOHHHOHHH" (by decide +kernel)
private theorem s46656_8431 : Covers 8431 46656 := three 8431 46656 s139968_8431 s139968_55087 s139968_101743
private theorem s46656_23983 : Covers 23983 46656 := word 23983 46656 "DDDDIIIDICOOHCOHHHHOHHI" (by decide +kernel)
private theorem s46656_39535 : Covers 39535 46656 := word 39535 46656 "DDDIDIICOHOHCOHHHCOHHOOOHHIDIIII" (by decide +kernel)
private theorem s15552_8431 : Covers 8431 15552 := three 8431 15552 s46656_8431 s46656_23983 s46656_39535
private theorem s15552_13615 : Covers 13615 15552 := word 13615 15552 "DDDIDICOOHHOOHHICOHHOOOHHIDIIII" (by decide +kernel)
private theorem s5184_3247 : Covers 3247 5184 := three 3247 5184 s15552_3247 s15552_8431 s15552_13615
private theorem s2592_655 : Covers 655 2592 := two 655 2592 s5184_655 s5184_3247
private theorem s2592_1951 : Covers 1951 2592 := word 1951 2592 "ODDDDICOOOOOHHIDIIIICOHHIDDIDIDIIICOHHHHHHH" (by decide +kernel)
private theorem s1296_655 : Covers 655 1296 := two 655 1296 s2592_655 s2592_1951
private theorem s1296_1087 : Covers 1087 1296 := word 1087 1296 "DDIDDDICOOOOHHIDIIICOHHHHOHHI" (by decide +kernel)
private theorem s432_223 : Covers 223 432 := three 223 432 s1296_223 s1296_655 s1296_1087
private theorem s432_367 : Covers 367 432 := word 367 432 "COH" (by decide +kernel)
theorem s144_79 : Covers 79 144 := three 79 144 s432_79 s432_223 s432_367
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
theorem s3_3 : Covers 3 3 := nonunit 3 3 (by decide) (by decide)
end CollatzRiseRowTable
