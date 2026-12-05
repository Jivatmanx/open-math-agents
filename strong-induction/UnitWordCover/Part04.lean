import CollatzUnitWords

namespace CollatzUnitWordTable
open CollatzUnitWords
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000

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
theorem s432_223 : Covers 223 432 := three 223 432 s1296_223 s1296_655 s1296_1087
private theorem s432_13 : Covers 13 432 := word 13 432 "DI" (by decide +kernel)
private theorem s432_157 : Covers 157 432 := word 157 432 "DI" (by decide +kernel)
private theorem s432_301 : Covers 301 432 := word 301 432 "DI" (by decide +kernel)
private theorem s144_13 : Covers 13 144 := three 13 144 s432_13 s432_157 s432_301
private theorem s432_61 : Covers 61 432 := word 61 432 "DI" (by decide +kernel)
private theorem s432_205 : Covers 205 432 := word 205 432 "DI" (by decide +kernel)
private theorem s432_349 : Covers 349 432 := word 349 432 "DI" (by decide +kernel)
private theorem s144_61 : Covers 61 144 := three 61 144 s432_61 s432_205 s432_349
private theorem s432_109 : Covers 109 432 := word 109 432 "DI" (by decide +kernel)
private theorem s432_253 : Covers 253 432 := word 253 432 "DI" (by decide +kernel)
private theorem s432_397 : Covers 397 432 := word 397 432 "DI" (by decide +kernel)
private theorem s144_109 : Covers 109 144 := three 109 144 s432_109 s432_253 s432_397
private theorem s48_13 : Covers 13 48 := three 13 48 s144_13 s144_61 s144_109
private theorem s432_37 : Covers 37 432 := word 37 432 "DI" (by decide +kernel)
private theorem s432_181 : Covers 181 432 := word 181 432 "DI" (by decide +kernel)
private theorem s432_325 : Covers 325 432 := word 325 432 "DI" (by decide +kernel)
private theorem s144_37 : Covers 37 144 := three 37 144 s432_37 s432_181 s432_325
private theorem s432_85 : Covers 85 432 := word 85 432 "DI" (by decide +kernel)
private theorem s432_229 : Covers 229 432 := word 229 432 "DI" (by decide +kernel)
private theorem s432_373 : Covers 373 432 := word 373 432 "DI" (by decide +kernel)
private theorem s144_85 : Covers 85 144 := three 85 144 s432_85 s432_229 s432_373
private theorem s432_133 : Covers 133 432 := word 133 432 "DI" (by decide +kernel)
private theorem s432_277 : Covers 277 432 := word 277 432 "DI" (by decide +kernel)
private theorem s432_421 : Covers 421 432 := word 421 432 "DI" (by decide +kernel)
private theorem s144_133 : Covers 133 144 := three 133 144 s432_133 s432_277 s432_421
private theorem s48_37 : Covers 37 48 := three 37 48 s144_37 s144_85 s144_133
private theorem s24_13 : Covers 13 24 := two 13 24 s48_13 s48_37
private theorem s432_25 : Covers 25 432 := word 25 432 "DI" (by decide +kernel)
private theorem s432_169 : Covers 169 432 := word 169 432 "DI" (by decide +kernel)
private theorem s432_313 : Covers 313 432 := word 313 432 "DI" (by decide +kernel)
private theorem s144_25 : Covers 25 144 := three 25 144 s432_25 s432_169 s432_313
private theorem s432_73 : Covers 73 432 := word 73 432 "DI" (by decide +kernel)
private theorem s432_217 : Covers 217 432 := word 217 432 "DI" (by decide +kernel)
private theorem s432_361 : Covers 361 432 := word 361 432 "DI" (by decide +kernel)
private theorem s144_73 : Covers 73 144 := three 73 144 s432_73 s432_217 s432_361
private theorem s432_121 : Covers 121 432 := word 121 432 "DI" (by decide +kernel)
private theorem s432_265 : Covers 265 432 := word 265 432 "DI" (by decide +kernel)
private theorem s432_409 : Covers 409 432 := word 409 432 "DI" (by decide +kernel)
private theorem s144_121 : Covers 121 144 := three 121 144 s432_121 s432_265 s432_409
private theorem s48_25 : Covers 25 48 := three 25 48 s144_25 s144_73 s144_121
private theorem s432_49 : Covers 49 432 := word 49 432 "DI" (by decide +kernel)
private theorem s432_193 : Covers 193 432 := word 193 432 "DI" (by decide +kernel)
private theorem s432_337 : Covers 337 432 := word 337 432 "DI" (by decide +kernel)
private theorem s144_49 : Covers 49 144 := three 49 144 s432_49 s432_193 s432_337
private theorem s432_97 : Covers 97 432 := word 97 432 "DI" (by decide +kernel)
private theorem s432_241 : Covers 241 432 := word 241 432 "DI" (by decide +kernel)
private theorem s432_385 : Covers 385 432 := word 385 432 "DI" (by decide +kernel)
private theorem s144_97 : Covers 97 144 := three 97 144 s432_97 s432_241 s432_385
private theorem s432_145 : Covers 145 432 := word 145 432 "DI" (by decide +kernel)
private theorem s432_289 : Covers 289 432 := word 289 432 "DI" (by decide +kernel)
private theorem s432_433 : Covers 433 432 := word 433 432 "DI" (by decide +kernel)
private theorem s144_145 : Covers 145 144 := three 145 144 s432_145 s432_289 s432_433
private theorem s48_49 : Covers 49 48 := three 49 48 s144_49 s144_97 s144_145
private theorem s24_25 : Covers 25 24 := two 25 24 s48_25 s48_49
theorem s12_13 : Covers 13 12 := two 13 12 s24_13 s24_25
private theorem s25509168_266623 : Covers 266623 25509168 := word 266623 25509168 "DDICOOOOOHHIDIIIIDICOOHOOHHOHOOOOHHOOHHOHHI" (by decide +kernel)
private theorem s25509168_8769679 : Covers 8769679 25509168 := word 8769679 25509168 "DDDDIDIIDIDIIDIIIDDIICOHOOHOOOOHOOHOHHHHHOOHHI" (by decide +kernel)
private theorem s25509168_17272735 : Covers 17272735 25509168 := word 17272735 25509168 "DDDDICOOOOOOOHHOOHOHOHOHHHHHHI" (by decide +kernel)
theorem s8503056_266623 : Covers 266623 8503056 := three 266623 8503056 s25509168_266623 s25509168_8769679 s25509168_17272735
theorem s8503056_3100975 : Covers 3100975 8503056 := word 3100975 8503056 "DDDDIDIIDIDIIDIIIDDICOOOHHOOOHOOHOHHHHHOOHHI" (by decide +kernel)
theorem s432_367 : Covers 367 432 := word 367 432 "COH" (by decide +kernel)
theorem s3_3 : Covers 3 3 := nonunit 3 3 (by decide) (by decide)
end CollatzUnitWordTable
