import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 5 432 O
private theorem c432_5 : Covers 5 432 := certified 5 432 3 288 (by decide) (
    block ⟨5,432⟩ ⟨3,288⟩ ⟨5,432⟩ "O" (by decide +kernel))
-- row 149 432 O
private theorem c432_149 : Covers 149 432 := certified 149 432 99 288 (by decide) (
    block ⟨149,432⟩ ⟨99,288⟩ ⟨149,432⟩ "O" (by decide +kernel))
-- row 293 432 O
private theorem c432_293 : Covers 293 432 := certified 293 432 195 288 (by decide) (
    block ⟨293,432⟩ ⟨195,288⟩ ⟨293,432⟩ "O" (by decide +kernel))
private theorem c144_5 : Covers 5 144 := three 5 144 c432_5 c432_149 c432_293
-- row 53 432 O
private theorem c432_53 : Covers 53 432 := certified 53 432 35 288 (by decide) (
    block ⟨53,432⟩ ⟨35,288⟩ ⟨53,432⟩ "O" (by decide +kernel))
-- row 197 432 O
private theorem c432_197 : Covers 197 432 := certified 197 432 131 288 (by decide) (
    block ⟨197,432⟩ ⟨131,288⟩ ⟨197,432⟩ "O" (by decide +kernel))
-- row 341 432 O
private theorem c432_341 : Covers 341 432 := certified 341 432 227 288 (by decide) (
    block ⟨341,432⟩ ⟨227,288⟩ ⟨341,432⟩ "O" (by decide +kernel))
private theorem c144_53 : Covers 53 144 := three 53 144 c432_53 c432_197 c432_341
-- row 101 432 O
private theorem c432_101 : Covers 101 432 := certified 101 432 67 288 (by decide) (
    block ⟨101,432⟩ ⟨67,288⟩ ⟨101,432⟩ "O" (by decide +kernel))
-- row 245 432 O
private theorem c432_245 : Covers 245 432 := certified 245 432 163 288 (by decide) (
    block ⟨245,432⟩ ⟨163,288⟩ ⟨245,432⟩ "O" (by decide +kernel))
-- row 389 432 O
private theorem c432_389 : Covers 389 432 := certified 389 432 259 288 (by decide) (
    block ⟨389,432⟩ ⟨259,288⟩ ⟨389,432⟩ "O" (by decide +kernel))
private theorem c144_101 : Covers 101 144 := three 101 144 c432_101 c432_245 c432_389
private theorem c48_5 : Covers 5 48 := three 5 48 c144_5 c144_53 c144_101
-- row 21 432 C
private theorem c432_21 : Covers 21 432 := certified 21 432 7 144 (by decide) (
    block ⟨21,432⟩ ⟨7,144⟩ ⟨21,432⟩ "C" (by decide +kernel))
-- row 165 432 C
private theorem c432_165 : Covers 165 432 := certified 165 432 55 144 (by decide) (
    block ⟨165,432⟩ ⟨55,144⟩ ⟨165,432⟩ "C" (by decide +kernel))
-- row 309 432 C
private theorem c432_309 : Covers 309 432 := certified 309 432 103 144 (by decide) (
    block ⟨309,432⟩ ⟨103,144⟩ ⟨309,432⟩ "C" (by decide +kernel))
private theorem c144_21 : Covers 21 144 := three 21 144 c432_21 c432_165 c432_309
-- row 69 432 DI
private theorem c432_69 : Covers 69 432 := certified 69 432 52 324 (by decide) (
    block ⟨69,432⟩ ⟨52,324⟩ ⟨69,432⟩ "DI" (by decide +kernel))
-- row 213 432 DI
private theorem c432_213 : Covers 213 432 := certified 213 432 160 324 (by decide) (
    block ⟨213,432⟩ ⟨160,324⟩ ⟨213,432⟩ "DI" (by decide +kernel))
-- row 357 432 DI
private theorem c432_357 : Covers 357 432 := certified 357 432 268 324 (by decide) (
    block ⟨357,432⟩ ⟨268,324⟩ ⟨357,432⟩ "DI" (by decide +kernel))
private theorem c144_69 : Covers 69 144 := three 69 144 c432_69 c432_213 c432_357
-- row 117 432 DI
private theorem c432_117 : Covers 117 432 := certified 117 432 88 324 (by decide) (
    block ⟨117,432⟩ ⟨88,324⟩ ⟨117,432⟩ "DI" (by decide +kernel))
-- row 261 432 DI
private theorem c432_261 : Covers 261 432 := certified 261 432 196 324 (by decide) (
    block ⟨261,432⟩ ⟨196,324⟩ ⟨261,432⟩ "DI" (by decide +kernel))
-- row 405 432 DI
private theorem c432_405 : Covers 405 432 := certified 405 432 304 324 (by decide) (
    block ⟨405,432⟩ ⟨304,324⟩ ⟨405,432⟩ "DI" (by decide +kernel))
private theorem c144_117 : Covers 117 144 := three 117 144 c432_117 c432_261 c432_405
private theorem c48_21 : Covers 21 48 := three 21 48 c144_21 c144_69 c144_117
-- row 37 432 DI
private theorem c432_37 : Covers 37 432 := certified 37 432 28 324 (by decide) (
    block ⟨37,432⟩ ⟨28,324⟩ ⟨37,432⟩ "DI" (by decide +kernel))
-- row 181 432 DI
private theorem c432_181 : Covers 181 432 := certified 181 432 136 324 (by decide) (
    block ⟨181,432⟩ ⟨136,324⟩ ⟨181,432⟩ "DI" (by decide +kernel))
-- row 325 432 DI
private theorem c432_325 : Covers 325 432 := certified 325 432 244 324 (by decide) (
    block ⟨325,432⟩ ⟨244,324⟩ ⟨325,432⟩ "DI" (by decide +kernel))
private theorem c144_37 : Covers 37 144 := three 37 144 c432_37 c432_181 c432_325
-- row 85 432 DI
private theorem c432_85 : Covers 85 432 := certified 85 432 64 324 (by decide) (
    block ⟨85,432⟩ ⟨64,324⟩ ⟨85,432⟩ "DI" (by decide +kernel))
-- row 229 432 DI
private theorem c432_229 : Covers 229 432 := certified 229 432 172 324 (by decide) (
    block ⟨229,432⟩ ⟨172,324⟩ ⟨229,432⟩ "DI" (by decide +kernel))
-- row 373 432 DI
private theorem c432_373 : Covers 373 432 := certified 373 432 280 324 (by decide) (
    block ⟨373,432⟩ ⟨280,324⟩ ⟨373,432⟩ "DI" (by decide +kernel))
private theorem c144_85 : Covers 85 144 := three 85 144 c432_85 c432_229 c432_373
-- row 133 432 DI
private theorem c432_133 : Covers 133 432 := certified 133 432 100 324 (by decide) (
    block ⟨133,432⟩ ⟨100,324⟩ ⟨133,432⟩ "DI" (by decide +kernel))
-- row 277 432 DI
private theorem c432_277 : Covers 277 432 := certified 277 432 208 324 (by decide) (
    block ⟨277,432⟩ ⟨208,324⟩ ⟨277,432⟩ "DI" (by decide +kernel))
-- row 421 432 DI
private theorem c432_421 : Covers 421 432 := certified 421 432 316 324 (by decide) (
    block ⟨421,432⟩ ⟨316,324⟩ ⟨421,432⟩ "DI" (by decide +kernel))
private theorem c144_133 : Covers 133 144 := three 133 144 c432_133 c432_277 c432_421
private theorem c48_37 : Covers 37 48 := three 37 48 c144_37 c144_85 c144_133
private theorem c16_5 : Covers 5 16 := three 5 16 c48_5 c48_21 c48_37
-- row 13 432 DI
private theorem c432_13 : Covers 13 432 := certified 13 432 10 324 (by decide) (
    block ⟨13,432⟩ ⟨10,324⟩ ⟨13,432⟩ "DI" (by decide +kernel))
-- row 157 432 DI
private theorem c432_157 : Covers 157 432 := certified 157 432 118 324 (by decide) (
    block ⟨157,432⟩ ⟨118,324⟩ ⟨157,432⟩ "DI" (by decide +kernel))
-- row 301 432 DI
private theorem c432_301 : Covers 301 432 := certified 301 432 226 324 (by decide) (
    block ⟨301,432⟩ ⟨226,324⟩ ⟨301,432⟩ "DI" (by decide +kernel))
private theorem c144_13 : Covers 13 144 := three 13 144 c432_13 c432_157 c432_301
-- row 61 432 DI
private theorem c432_61 : Covers 61 432 := certified 61 432 46 324 (by decide) (
    block ⟨61,432⟩ ⟨46,324⟩ ⟨61,432⟩ "DI" (by decide +kernel))
-- row 205 432 DI
private theorem c432_205 : Covers 205 432 := certified 205 432 154 324 (by decide) (
    block ⟨205,432⟩ ⟨154,324⟩ ⟨205,432⟩ "DI" (by decide +kernel))
-- row 349 432 DI
private theorem c432_349 : Covers 349 432 := certified 349 432 262 324 (by decide) (
    block ⟨349,432⟩ ⟨262,324⟩ ⟨349,432⟩ "DI" (by decide +kernel))
private theorem c144_61 : Covers 61 144 := three 61 144 c432_61 c432_205 c432_349
-- row 109 432 DI
private theorem c432_109 : Covers 109 432 := certified 109 432 82 324 (by decide) (
    block ⟨109,432⟩ ⟨82,324⟩ ⟨109,432⟩ "DI" (by decide +kernel))
-- row 253 432 DI
private theorem c432_253 : Covers 253 432 := certified 253 432 190 324 (by decide) (
    block ⟨253,432⟩ ⟨190,324⟩ ⟨253,432⟩ "DI" (by decide +kernel))
-- row 397 432 DI
private theorem c432_397 : Covers 397 432 := certified 397 432 298 324 (by decide) (
    block ⟨397,432⟩ ⟨298,324⟩ ⟨397,432⟩ "DI" (by decide +kernel))
private theorem c144_109 : Covers 109 144 := three 109 144 c432_109 c432_253 c432_397
private theorem c48_13 : Covers 13 48 := three 13 48 c144_13 c144_61 c144_109
-- row 29 432 O
private theorem c432_29 : Covers 29 432 := certified 29 432 19 288 (by decide) (
    block ⟨29,432⟩ ⟨19,288⟩ ⟨29,432⟩ "O" (by decide +kernel))
-- row 173 432 O
private theorem c432_173 : Covers 173 432 := certified 173 432 115 288 (by decide) (
    block ⟨173,432⟩ ⟨115,288⟩ ⟨173,432⟩ "O" (by decide +kernel))
-- row 317 432 O
private theorem c432_317 : Covers 317 432 := certified 317 432 211 288 (by decide) (
    block ⟨317,432⟩ ⟨211,288⟩ ⟨317,432⟩ "O" (by decide +kernel))
private theorem c144_29 : Covers 29 144 := three 29 144 c432_29 c432_173 c432_317
-- row 77 432 O
private theorem c432_77 : Covers 77 432 := certified 77 432 51 288 (by decide) (
    block ⟨77,432⟩ ⟨51,288⟩ ⟨77,432⟩ "O" (by decide +kernel))
-- row 221 432 O
private theorem c432_221 : Covers 221 432 := certified 221 432 147 288 (by decide) (
    block ⟨221,432⟩ ⟨147,288⟩ ⟨221,432⟩ "O" (by decide +kernel))
-- row 365 432 O
private theorem c432_365 : Covers 365 432 := certified 365 432 243 288 (by decide) (
    block ⟨365,432⟩ ⟨243,288⟩ ⟨365,432⟩ "O" (by decide +kernel))
private theorem c144_77 : Covers 77 144 := three 77 144 c432_77 c432_221 c432_365
-- row 125 432 O
private theorem c432_125 : Covers 125 432 := certified 125 432 83 288 (by decide) (
    block ⟨125,432⟩ ⟨83,288⟩ ⟨125,432⟩ "O" (by decide +kernel))
-- row 269 432 O
private theorem c432_269 : Covers 269 432 := certified 269 432 179 288 (by decide) (
    block ⟨269,432⟩ ⟨179,288⟩ ⟨269,432⟩ "O" (by decide +kernel))
-- row 413 432 O
private theorem c432_413 : Covers 413 432 := certified 413 432 275 288 (by decide) (
    block ⟨413,432⟩ ⟨275,288⟩ ⟨413,432⟩ "O" (by decide +kernel))
private theorem c144_125 : Covers 125 144 := three 125 144 c432_125 c432_269 c432_413
private theorem c48_29 : Covers 29 48 := three 29 48 c144_29 c144_77 c144_125
-- row 45 432 DI
private theorem c432_45 : Covers 45 432 := certified 45 432 34 324 (by decide) (
    block ⟨45,432⟩ ⟨34,324⟩ ⟨45,432⟩ "DI" (by decide +kernel))
-- row 189 432 DI
private theorem c432_189 : Covers 189 432 := certified 189 432 142 324 (by decide) (
    block ⟨189,432⟩ ⟨142,324⟩ ⟨189,432⟩ "DI" (by decide +kernel))
-- row 333 432 DI
private theorem c432_333 : Covers 333 432 := certified 333 432 250 324 (by decide) (
    block ⟨333,432⟩ ⟨250,324⟩ ⟨333,432⟩ "DI" (by decide +kernel))
private theorem c144_45 : Covers 45 144 := three 45 144 c432_45 c432_189 c432_333
-- row 93 432 C
private theorem c432_93 : Covers 93 432 := certified 93 432 31 144 (by decide) (
    block ⟨93,432⟩ ⟨31,144⟩ ⟨93,432⟩ "C" (by decide +kernel))
-- row 237 432 C
private theorem c432_237 : Covers 237 432 := certified 237 432 79 144 (by decide) (
    block ⟨237,432⟩ ⟨79,144⟩ ⟨237,432⟩ "C" (by decide +kernel))
-- row 381 432 C
private theorem c432_381 : Covers 381 432 := certified 381 432 127 144 (by decide) (
    block ⟨381,432⟩ ⟨127,144⟩ ⟨381,432⟩ "C" (by decide +kernel))
private theorem c144_93 : Covers 93 144 := three 93 144 c432_93 c432_237 c432_381
-- row 141 432 DI
private theorem c432_141 : Covers 141 432 := certified 141 432 106 324 (by decide) (
    block ⟨141,432⟩ ⟨106,324⟩ ⟨141,432⟩ "DI" (by decide +kernel))
-- row 285 432 DI
private theorem c432_285 : Covers 285 432 := certified 285 432 214 324 (by decide) (
    block ⟨285,432⟩ ⟨214,324⟩ ⟨285,432⟩ "DI" (by decide +kernel))
-- row 429 432 DI
private theorem c432_429 : Covers 429 432 := certified 429 432 322 324 (by decide) (
    block ⟨429,432⟩ ⟨322,324⟩ ⟨429,432⟩ "DI" (by decide +kernel))
private theorem c144_141 : Covers 141 144 := three 141 144 c432_141 c432_285 c432_429
private theorem c48_45 : Covers 45 48 := three 45 48 c144_45 c144_93 c144_141
private theorem c16_13 : Covers 13 16 := three 13 16 c48_13 c48_29 c48_45
private theorem c8_5 : Covers 5 8 := two 5 8 c16_5 c16_13
-- row 9 432 DI
private theorem c432_9 : Covers 9 432 := certified 9 432 7 324 (by decide) (
    block ⟨9,432⟩ ⟨7,324⟩ ⟨9,432⟩ "DI" (by decide +kernel))
-- row 153 432 DI
private theorem c432_153 : Covers 153 432 := certified 153 432 115 324 (by decide) (
    block ⟨153,432⟩ ⟨115,324⟩ ⟨153,432⟩ "DI" (by decide +kernel))
-- row 297 432 DI
private theorem c432_297 : Covers 297 432 := certified 297 432 223 324 (by decide) (
    block ⟨297,432⟩ ⟨223,324⟩ ⟨297,432⟩ "DI" (by decide +kernel))
private theorem c144_9 : Covers 9 144 := three 9 144 c432_9 c432_153 c432_297
-- row 57 432 C
private theorem c432_57 : Covers 57 432 := certified 57 432 19 144 (by decide) (
    block ⟨57,432⟩ ⟨19,144⟩ ⟨57,432⟩ "C" (by decide +kernel))
-- row 201 432 C
private theorem c432_201 : Covers 201 432 := certified 201 432 67 144 (by decide) (
    block ⟨201,432⟩ ⟨67,144⟩ ⟨201,432⟩ "C" (by decide +kernel))
-- row 345 432 C
private theorem c432_345 : Covers 345 432 := certified 345 432 115 144 (by decide) (
    block ⟨345,432⟩ ⟨115,144⟩ ⟨345,432⟩ "C" (by decide +kernel))
private theorem c144_57 : Covers 57 144 := three 57 144 c432_57 c432_201 c432_345
-- row 105 432 DI
private theorem c432_105 : Covers 105 432 := certified 105 432 79 324 (by decide) (
    block ⟨105,432⟩ ⟨79,324⟩ ⟨105,432⟩ "DI" (by decide +kernel))
-- row 249 432 DI
private theorem c432_249 : Covers 249 432 := certified 249 432 187 324 (by decide) (
    block ⟨249,432⟩ ⟨187,324⟩ ⟨249,432⟩ "DI" (by decide +kernel))
-- row 393 432 DI
private theorem c432_393 : Covers 393 432 := certified 393 432 295 324 (by decide) (
    block ⟨393,432⟩ ⟨295,324⟩ ⟨393,432⟩ "DI" (by decide +kernel))
private theorem c144_105 : Covers 105 144 := three 105 144 c432_105 c432_249 c432_393
private theorem c48_9 : Covers 9 48 := three 9 48 c144_9 c144_57 c144_105
-- row 25 432 DI
private theorem c432_25 : Covers 25 432 := certified 25 432 19 324 (by decide) (
    block ⟨25,432⟩ ⟨19,324⟩ ⟨25,432⟩ "DI" (by decide +kernel))
-- row 169 432 DI
private theorem c432_169 : Covers 169 432 := certified 169 432 127 324 (by decide) (
    block ⟨169,432⟩ ⟨127,324⟩ ⟨169,432⟩ "DI" (by decide +kernel))
-- row 313 432 DI
private theorem c432_313 : Covers 313 432 := certified 313 432 235 324 (by decide) (
    block ⟨313,432⟩ ⟨235,324⟩ ⟨313,432⟩ "DI" (by decide +kernel))
private theorem c144_25 : Covers 25 144 := three 25 144 c432_25 c432_169 c432_313
-- row 73 432 DI
private theorem c432_73 : Covers 73 432 := certified 73 432 55 324 (by decide) (
    block ⟨73,432⟩ ⟨55,324⟩ ⟨73,432⟩ "DI" (by decide +kernel))
-- row 217 432 DI
private theorem c432_217 : Covers 217 432 := certified 217 432 163 324 (by decide) (
    block ⟨217,432⟩ ⟨163,324⟩ ⟨217,432⟩ "DI" (by decide +kernel))
-- row 361 432 DI
private theorem c432_361 : Covers 361 432 := certified 361 432 271 324 (by decide) (
    block ⟨361,432⟩ ⟨271,324⟩ ⟨361,432⟩ "DI" (by decide +kernel))
private theorem c144_73 : Covers 73 144 := three 73 144 c432_73 c432_217 c432_361
-- row 121 432 DI
private theorem c432_121 : Covers 121 432 := certified 121 432 91 324 (by decide) (
    block ⟨121,432⟩ ⟨91,324⟩ ⟨121,432⟩ "DI" (by decide +kernel))
-- row 265 432 DI
private theorem c432_265 : Covers 265 432 := certified 265 432 199 324 (by decide) (
    block ⟨265,432⟩ ⟨199,324⟩ ⟨265,432⟩ "DI" (by decide +kernel))
-- row 409 432 DI
private theorem c432_409 : Covers 409 432 := certified 409 432 307 324 (by decide) (
    block ⟨409,432⟩ ⟨307,324⟩ ⟨409,432⟩ "DI" (by decide +kernel))
private theorem c144_121 : Covers 121 144 := three 121 144 c432_121 c432_265 c432_409
private theorem c48_25 : Covers 25 48 := three 25 48 c144_25 c144_73 c144_121
-- row 41 432 O
private theorem c432_41 : Covers 41 432 := certified 41 432 27 288 (by decide) (
    block ⟨41,432⟩ ⟨27,288⟩ ⟨41,432⟩ "O" (by decide +kernel))
-- row 185 432 O
private theorem c432_185 : Covers 185 432 := certified 185 432 123 288 (by decide) (
    block ⟨185,432⟩ ⟨123,288⟩ ⟨185,432⟩ "O" (by decide +kernel))
-- row 329 432 O
private theorem c432_329 : Covers 329 432 := certified 329 432 219 288 (by decide) (
    block ⟨329,432⟩ ⟨219,288⟩ ⟨329,432⟩ "O" (by decide +kernel))
private theorem c144_41 : Covers 41 144 := three 41 144 c432_41 c432_185 c432_329
-- row 89 432 O
private theorem c432_89 : Covers 89 432 := certified 89 432 59 288 (by decide) (
    block ⟨89,432⟩ ⟨59,288⟩ ⟨89,432⟩ "O" (by decide +kernel))
-- row 233 432 O
private theorem c432_233 : Covers 233 432 := certified 233 432 155 288 (by decide) (
    block ⟨233,432⟩ ⟨155,288⟩ ⟨233,432⟩ "O" (by decide +kernel))
-- row 377 432 O
private theorem c432_377 : Covers 377 432 := certified 377 432 251 288 (by decide) (
    block ⟨377,432⟩ ⟨251,288⟩ ⟨377,432⟩ "O" (by decide +kernel))
private theorem c144_89 : Covers 89 144 := three 89 144 c432_89 c432_233 c432_377
-- row 137 432 O
private theorem c432_137 : Covers 137 432 := certified 137 432 91 288 (by decide) (
    block ⟨137,432⟩ ⟨91,288⟩ ⟨137,432⟩ "O" (by decide +kernel))
-- row 281 432 O
private theorem c432_281 : Covers 281 432 := certified 281 432 187 288 (by decide) (
    block ⟨281,432⟩ ⟨187,288⟩ ⟨281,432⟩ "O" (by decide +kernel))
-- row 425 432 O
private theorem c432_425 : Covers 425 432 := certified 425 432 283 288 (by decide) (
    block ⟨425,432⟩ ⟨283,288⟩ ⟨425,432⟩ "O" (by decide +kernel))
private theorem c144_137 : Covers 137 144 := three 137 144 c432_137 c432_281 c432_425
private theorem c48_41 : Covers 41 48 := three 41 48 c144_41 c144_89 c144_137
private theorem c16_9 : Covers 9 16 := three 9 16 c48_9 c48_25 c48_41
-- row 17 432 O
private theorem c432_17 : Covers 17 432 := certified 17 432 11 288 (by decide) (
    block ⟨17,432⟩ ⟨11,288⟩ ⟨17,432⟩ "O" (by decide +kernel))
-- row 161 432 O
private theorem c432_161 : Covers 161 432 := certified 161 432 107 288 (by decide) (
    block ⟨161,432⟩ ⟨107,288⟩ ⟨161,432⟩ "O" (by decide +kernel))
-- row 305 432 O
private theorem c432_305 : Covers 305 432 := certified 305 432 203 288 (by decide) (
    block ⟨305,432⟩ ⟨203,288⟩ ⟨305,432⟩ "O" (by decide +kernel))
private theorem c144_17 : Covers 17 144 := three 17 144 c432_17 c432_161 c432_305
-- row 65 432 O
private theorem c432_65 : Covers 65 432 := certified 65 432 43 288 (by decide) (
    block ⟨65,432⟩ ⟨43,288⟩ ⟨65,432⟩ "O" (by decide +kernel))
-- row 209 432 O
private theorem c432_209 : Covers 209 432 := certified 209 432 139 288 (by decide) (
    block ⟨209,432⟩ ⟨139,288⟩ ⟨209,432⟩ "O" (by decide +kernel))
-- row 353 432 O
private theorem c432_353 : Covers 353 432 := certified 353 432 235 288 (by decide) (
    block ⟨353,432⟩ ⟨235,288⟩ ⟨353,432⟩ "O" (by decide +kernel))
private theorem c144_65 : Covers 65 144 := three 65 144 c432_65 c432_209 c432_353
-- row 113 432 O
private theorem c432_113 : Covers 113 432 := certified 113 432 75 288 (by decide) (
    block ⟨113,432⟩ ⟨75,288⟩ ⟨113,432⟩ "O" (by decide +kernel))
-- row 257 432 O
private theorem c432_257 : Covers 257 432 := certified 257 432 171 288 (by decide) (
    block ⟨257,432⟩ ⟨171,288⟩ ⟨257,432⟩ "O" (by decide +kernel))
-- row 401 432 O
private theorem c432_401 : Covers 401 432 := certified 401 432 267 288 (by decide) (
    block ⟨401,432⟩ ⟨267,288⟩ ⟨401,432⟩ "O" (by decide +kernel))
private theorem c144_113 : Covers 113 144 := three 113 144 c432_113 c432_257 c432_401
private theorem c48_17 : Covers 17 48 := three 17 48 c144_17 c144_65 c144_113
-- row 33 432 DI
private theorem c432_33 : Covers 33 432 := certified 33 432 25 324 (by decide) (
    block ⟨33,432⟩ ⟨25,324⟩ ⟨33,432⟩ "DI" (by decide +kernel))
-- row 177 432 DI
private theorem c432_177 : Covers 177 432 := certified 177 432 133 324 (by decide) (
    block ⟨177,432⟩ ⟨133,324⟩ ⟨177,432⟩ "DI" (by decide +kernel))
-- row 321 432 DI
private theorem c432_321 : Covers 321 432 := certified 321 432 241 324 (by decide) (
    block ⟨321,432⟩ ⟨241,324⟩ ⟨321,432⟩ "DI" (by decide +kernel))
private theorem c144_33 : Covers 33 144 := three 33 144 c432_33 c432_177 c432_321
-- row 81 432 DI
private theorem c432_81 : Covers 81 432 := certified 81 432 61 324 (by decide) (
    block ⟨81,432⟩ ⟨61,324⟩ ⟨81,432⟩ "DI" (by decide +kernel))
-- row 225 432 DI
private theorem c432_225 : Covers 225 432 := certified 225 432 169 324 (by decide) (
    block ⟨225,432⟩ ⟨169,324⟩ ⟨225,432⟩ "DI" (by decide +kernel))
-- row 369 432 DI
private theorem c432_369 : Covers 369 432 := certified 369 432 277 324 (by decide) (
    block ⟨369,432⟩ ⟨277,324⟩ ⟨369,432⟩ "DI" (by decide +kernel))
private theorem c144_81 : Covers 81 144 := three 81 144 c432_81 c432_225 c432_369
-- row 129 432 C
private theorem c432_129 : Covers 129 432 := certified 129 432 43 144 (by decide) (
    block ⟨129,432⟩ ⟨43,144⟩ ⟨129,432⟩ "C" (by decide +kernel))
-- row 273 432 C
private theorem c432_273 : Covers 273 432 := certified 273 432 91 144 (by decide) (
    block ⟨273,432⟩ ⟨91,144⟩ ⟨273,432⟩ "C" (by decide +kernel))
-- row 417 432 C
private theorem c432_417 : Covers 417 432 := certified 417 432 139 144 (by decide) (
    block ⟨417,432⟩ ⟨139,144⟩ ⟨417,432⟩ "C" (by decide +kernel))
private theorem c144_129 : Covers 129 144 := three 129 144 c432_129 c432_273 c432_417
private theorem c48_33 : Covers 33 48 := three 33 48 c144_33 c144_81 c144_129
-- row 49 432 DI
private theorem c432_49 : Covers 49 432 := certified 49 432 37 324 (by decide) (
    block ⟨49,432⟩ ⟨37,324⟩ ⟨49,432⟩ "DI" (by decide +kernel))
-- row 193 432 DI
private theorem c432_193 : Covers 193 432 := certified 193 432 145 324 (by decide) (
    block ⟨193,432⟩ ⟨145,324⟩ ⟨193,432⟩ "DI" (by decide +kernel))
-- row 337 432 DI
private theorem c432_337 : Covers 337 432 := certified 337 432 253 324 (by decide) (
    block ⟨337,432⟩ ⟨253,324⟩ ⟨337,432⟩ "DI" (by decide +kernel))
private theorem c144_49 : Covers 49 144 := three 49 144 c432_49 c432_193 c432_337
-- row 97 432 DI
private theorem c432_97 : Covers 97 432 := certified 97 432 73 324 (by decide) (
    block ⟨97,432⟩ ⟨73,324⟩ ⟨97,432⟩ "DI" (by decide +kernel))
-- row 241 432 DI
private theorem c432_241 : Covers 241 432 := certified 241 432 181 324 (by decide) (
    block ⟨241,432⟩ ⟨181,324⟩ ⟨241,432⟩ "DI" (by decide +kernel))
-- row 385 432 DI
private theorem c432_385 : Covers 385 432 := certified 385 432 289 324 (by decide) (
    block ⟨385,432⟩ ⟨289,324⟩ ⟨385,432⟩ "DI" (by decide +kernel))
private theorem c144_97 : Covers 97 144 := three 97 144 c432_97 c432_241 c432_385
-- row 145 432 DI
private theorem c432_145 : Covers 145 432 := certified 145 432 109 324 (by decide) (
    block ⟨145,432⟩ ⟨109,324⟩ ⟨145,432⟩ "DI" (by decide +kernel))
-- row 289 432 DI
private theorem c432_289 : Covers 289 432 := certified 289 432 217 324 (by decide) (
    block ⟨289,432⟩ ⟨217,324⟩ ⟨289,432⟩ "DI" (by decide +kernel))
-- row 433 432 DI
private theorem c432_433 : Covers 433 432 := certified 433 432 325 324 (by decide) (
    block ⟨433,432⟩ ⟨325,324⟩ ⟨433,432⟩ "DI" (by decide +kernel))
private theorem c144_145 : Covers 145 144 := three 145 144 c432_145 c432_289 c432_433
private theorem c48_49 : Covers 49 48 := three 49 48 c144_49 c144_97 c144_145
private theorem c16_17 : Covers 17 16 := three 17 16 c48_17 c48_33 c48_49
private theorem c8_9 : Covers 9 8 := two 9 8 c16_9 c16_17
theorem c4_5 : Covers 5 4 := two 5 4 c8_5 c8_9
-- row 1407 5184 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIDDIIDDIDIIDIICOHOHHHHHOHHI
private theorem c5184_1407 : Covers 1407 5184 := certified 1407 5184 1055 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨1407,5184⟩ ⟨1055,3888⟩ ⟨67555,248832⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1407,5184⟩ ⟨67555,248832⟩ ⟨577124,2125764⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1407,5184⟩ ⟨577124,2125764⟩ ⟨170996,629856⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1407,5184⟩ ⟨170996,629856⟩ ⟨56996,209952⟩ "HHOHHIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1407,5184⟩ ⟨56996,209952⟩ ⟨80057,294912⟩ "IIDDIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1407,5184⟩ ⟨80057,294912⟩ ⟨5629,20736⟩ "ICOHOHHHHH" (by decide +kernel)) (
    block ⟨1407,5184⟩ ⟨5629,20736⟩ ⟨1407,5184⟩ "OHHI" (by decide +kernel))))))))
-- row 3135 15552 ODDDDIICODDIDIICOHOHOOOHHOHHHHHHIII
private theorem c15552_3135 : Covers 3135 15552 := certified 3135 15552 2787 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨3135,15552⟩ ⟨2787,13824⟩ ⟨267580,1327104⟩ "ODDDDIICOD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3135,15552⟩ ⟨267580,1327104⟩ ⟨535159,2654208⟩ "DIDIICOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3135,15552⟩ ⟨535159,2654208⟩ ⟨42332,209952⟩ "OOOHHOHHHH" (by decide +kernel)) (
    block ⟨3135,15552⟩ ⟨42332,209952⟩ ⟨3135,15552⟩ "HHIII" (by decide +kernel)))))
-- row 8319 15552 OODDDDDDIICOHCOHHOOOHHIDIIIIDDDIIIIIDDIICOHCOHOHHHHHHHHI
private theorem c15552_8319 : Covers 8319 15552 := certified 8319 15552 6239 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨8319,15552⟩ ⟨6239,11664⟩ ⟨399331,746496⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8319,15552⟩ ⟨399331,746496⟩ ⟨3411476,6377292⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8319,15552⟩ ⟨3411476,6377292⟩ ⟨898492,1679616⟩ "HHIDIIIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8319,15552⟩ ⟨898492,1679616⟩ ⟨420691,786432⟩ "DIIIIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8319,15552⟩ ⟨420691,786432⟩ ⟨399328,746496⟩ "COHCOHOHHH" (by decide +kernel)) (
    block ⟨8319,15552⟩ ⟨399328,746496⟩ ⟨8319,15552⟩ "HHHHHI" (by decide +kernel)))))))
-- row 13503 139968 ODDDDIIDIDDDIICOHOOOHOHOHHHHHHICOHHII
private theorem c139968_13503 : Covers 13503 139968 := certified 13503 139968 12003 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨13503,139968⟩ ⟨12003,124416⟩ ⟨341426,3538944⟩ "ODDDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13503,139968⟩ ⟨341426,3538944⟩ ⟨4609250,47775744⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13503,139968⟩ ⟨4609250,47775744⟩ ⟨40511,419904⟩ "HOHOHHHHHH" (by decide +kernel)) (
    block ⟨13503,139968⟩ ⟨40511,419904⟩ ⟨13503,139968⟩ "ICOHHII" (by decide +kernel)))))
-- row 60159 139968 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIICODDIDIICOHOHCOHHHHIDIDIDDDDIIDIIIIDIIIICOHHOHHOHHOOOHHHHI
private theorem c139968_60159 : Covers 60159 139968 := certified 60159 139968 45119 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨45119,104976⟩ ⟨2887651,6718464⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨2887651,6718464⟩ ⟨24669116,57395628⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨24669116,57395628⟩ ⟨7309364,17006112⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨7309364,17006112⟩ ⟨1218225,2834352⟩ "HHOHHIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨1218225,2834352⟩ ⟨9745801,22674816⟩ "ODDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨9745801,22674816⟩ ⟨2741006,6377292⟩ "OHCOHHHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨2741006,6377292⟩ ⟨34651718,80621568⟩ "IDIDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨34651718,80621568⟩ ⟨8112333,18874368⟩ "IIIIDIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60159,139968⟩ ⟨8112333,18874368⟩ ⟨641699,1492992⟩ "OHHOHHOHHO" (by decide +kernel)) (
    block ⟨60159,139968⟩ ⟨641699,1492992⟩ ⟨60159,139968⟩ "OOHHHHI" (by decide +kernel)))))))))))
-- row 106815 139968 ODDIDDDIDIDDDIICOHOOOHOHHHHHHOHHICOHHII
private theorem c139968_106815 : Covers 106815 139968 := certified 106815 139968 94947 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨106815,139968⟩ ⟨94947,124416⟩ ⟨2700721,3538944⟩ "ODDIDDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨106815,139968⟩ ⟨2700721,3538944⟩ ⟨48612977,63700992⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨106815,139968⟩ ⟨48612977,63700992⟩ ⟨1281788,1679616⟩ "OHOHHHHHHO" (by decide +kernel)) (
    block ⟨106815,139968⟩ ⟨1281788,1679616⟩ ⟨106815,139968⟩ "HHICOHHII" (by decide +kernel)))))
private theorem c46656_13503 : Covers 13503 46656 := three 13503 46656 c139968_13503 c139968_60159 c139968_106815
-- row 29055 46656 DDDIICOHOOOOHHHHI
private theorem c46656_29055 : Covers 29055 46656 := certified 29055 46656 17218 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨29055,46656⟩ ⟨17218,27648⟩ ⟨309923,497664⟩ "DDDIICOHOO" (by decide +kernel)) (
    block ⟨29055,46656⟩ ⟨309923,497664⟩ ⟨29055,46656⟩ "OOHHHHI" (by decide +kernel)))
-- row 44607 46656 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIICODDIDIICOHOHCOHHHHIDIDIDDDDIIDIIIIDIIICOHHHHOHHOOOHHHHI
private theorem c46656_44607 : Covers 44607 46656 := certified 44607 46656 33455 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨33455,34992⟩ ⟨2141155,2239488⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨2141155,2239488⟩ ⟨18291824,19131876⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨18291824,19131876⟩ ⟨5419796,5668704⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨5419796,5668704⟩ ⟨903297,944784⟩ "HHOHHIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨903297,944784⟩ ⟨7226377,7558272⟩ "ODDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨7226377,7558272⟩ ⟨2032418,2125764⟩ "OHCOHHHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨2032418,2125764⟩ ⟨25693766,26873856⟩ "IDIDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨25693766,26873856⟩ ⟨13534160,14155776⟩ "IIIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44607,46656⟩ ⟨13534160,14155776⟩ ⟨1070576,1119744⟩ "HHHHOHHOOO" (by decide +kernel)) (
    block ⟨44607,46656⟩ ⟨1070576,1119744⟩ ⟨44607,46656⟩ "HHHHI" (by decide +kernel)))))))))))
private theorem c15552_13503 : Covers 13503 15552 := three 13503 15552 c46656_13503 c46656_29055 c46656_44607
private theorem c5184_3135 : Covers 3135 5184 := three 3135 5184 c15552_3135 c15552_8319 c15552_13503
-- row 4863 5184 OODDDDDDIICOHCOHHOOOHHIDIIIIDIDIIIIICOHHOOHHHHI
private theorem c5184_4863 : Covers 4863 5184 := certified 4863 5184 3647 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨4863,5184⟩ ⟨3647,3888⟩ ⟨233443,248832⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4863,5184⟩ ⟨233443,248832⟩ ⟨1994300,2125764⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4863,5184⟩ ⟨1994300,2125764⟩ ⟨175081,186624⟩ "HHIDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4863,5184⟩ ⟨175081,186624⟩ ⟨51875,55296⟩ "DIIIIICOHH" (by decide +kernel)) (
    block ⟨4863,5184⟩ ⟨51875,55296⟩ ⟨4863,5184⟩ "OOHHHHI" (by decide +kernel))))))
theorem c1728_1407 : Covers 1407 1728 := three 1407 1728 c5184_1407 c5184_3135 c5184_4863
-- row 127 11664 OODDDDDDIIDIIIDDIDIICOHOHCOHOHHOOHHIDIDDIIDIIICOHHHHOOHHICOHHHHI
private theorem c11664_127 : Covers 127 11664 := certified 127 11664 95 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨127,11664⟩ ⟨95,8748⟩ ⟨6115,559872⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨127,11664⟩ ⟨6115,559872⟩ ⟨8587,786432⟩ "DIIIDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨127,11664⟩ ⟨8587,786432⟩ ⟨24454,2239488⟩ "COHOHCOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨127,11664⟩ ⟨24454,2239488⟩ ⟨24452,2239488⟩ "HOOHHIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨127,11664⟩ ⟨24452,2239488⟩ ⟨7244,663552⟩ "IIDIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨127,11664⟩ ⟨7244,663552⟩ ⟨1528,139968⟩ "HHOOHHICOH" (by decide +kernel)) (
    block ⟨127,11664⟩ ⟨1528,139968⟩ ⟨127,11664⟩ "HHHI" (by decide +kernel))))))))
-- row 4015 11664 DDDDDDDDIDIIICOHHHHHOOOHODDIIIDDIDIIIICOHHOHHHOHHHOH
private theorem c11664_4015 : Covers 4015 11664 := certified 4015 11664 3011 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨4015,11664⟩ ⟨3011,8748⟩ ⟨1027754,2985984⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4015,11664⟩ ⟨1027754,2985984⟩ ⟨42823,124416⟩ "IIICOHHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4015,11664⟩ ⟨42823,124416⟩ ⟨128471,373248⟩ "OOOHODDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4015,11664⟩ ⟨128471,373248⟩ ⟨609044,1769472⟩ "DDIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4015,11664⟩ ⟨609044,1769472⟩ ⟨5353,15552⟩ "HHOHHHOHHH" (by decide +kernel)) (
    block ⟨4015,11664⟩ ⟨5353,15552⟩ ⟨4015,11664⟩ "OH" (by decide +kernel)))))))
-- row 7903 11664 DDIDIICOHOHOOHHH
private theorem c11664_7903 : Covers 7903 11664 := certified 7903 11664 7025 10368 (by decide) (
    CollatzOneOddWords.append (block ⟨7903,11664⟩ ⟨7025,10368⟩ ⟨56198,82944⟩ "DDIDIICOHO" (by decide +kernel)) (
    block ⟨7903,11664⟩ ⟨56198,82944⟩ ⟨7903,11664⟩ "HOOHHH" (by decide +kernel)))
private theorem c3888_127 : Covers 127 3888 := three 127 3888 c11664_127 c11664_4015 c11664_7903
-- row 1423 3888 DDDDDIDIICOHOHCOHHOOHHIDIIICOHHHHI
private theorem c3888_1423 : Covers 1423 3888 := certified 1423 3888 949 2592 (by decide) (
    CollatzOneOddWords.append (block ⟨1423,3888⟩ ⟨949,2592⟩ ⟨53985,147456⟩ "DDDDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1423,3888⟩ ⟨53985,147456⟩ ⟨76868,209952⟩ "OHOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1423,3888⟩ ⟨76868,209952⟩ ⟨17080,46656⟩ "HHIDIIICOH" (by decide +kernel)) (
    block ⟨1423,3888⟩ ⟨17080,46656⟩ ⟨1423,3888⟩ "HHHI" (by decide +kernel)))))
-- row 2719 3888 DDDDDDDDIDIIICOHHHHHOOOHODDIIIDDIDIIICOHHHHHOHHHOH
private theorem c3888_2719 : Covers 2719 3888 := certified 2719 3888 2039 2916 (by decide) (
    CollatzOneOddWords.append (block ⟨2719,3888⟩ ⟨2039,2916⟩ ⟨695978,995328⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2719,3888⟩ ⟨695978,995328⟩ ⟨28999,41472⟩ "IIICOHHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2719,3888⟩ ⟨28999,41472⟩ ⟨86999,124416⟩ "OOOHODDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2719,3888⟩ ⟨86999,124416⟩ ⟨309328,442368⟩ "DDIDIIICOH" (by decide +kernel)) (
    block ⟨2719,3888⟩ ⟨309328,442368⟩ ⟨2719,3888⟩ "HHHHOHHHOH" (by decide +kernel))))))
private theorem c1296_127 : Covers 127 1296 := three 127 1296 c3888_127 c3888_1423 c3888_2719
-- row 559 1296 COHOH
private theorem c1296_559 : Covers 559 1296 := certified 559 1296 331 768 (by decide) (
    block ⟨559,1296⟩ ⟨331,768⟩ ⟨559,1296⟩ "COHOH" (by decide +kernel))
-- row 991 1296 OODDDDDDIIDIIIICOHHOHHICOHHHHI
private theorem c1296_991 : Covers 991 1296 := certified 991 1296 743 972 (by decide) (
    CollatzOneOddWords.append (block ⟨991,1296⟩ ⟨743,972⟩ ⟨47587,62208⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨991,1296⟩ ⟨47587,62208⟩ ⟨31724,41472⟩ "DIIIICOHHO" (by decide +kernel)) (
    block ⟨991,1296⟩ ⟨31724,41472⟩ ⟨991,1296⟩ "HHICOHHHHI" (by decide +kernel))))
private theorem c432_127 : Covers 127 432 := three 127 432 c1296_127 c1296_559 c1296_991
-- row 271 432 ODDDDIDIIICOHHHHH
private theorem c432_271 : Covers 271 432 := certified 271 432 203 324 (by decide) (
    CollatzOneOddWords.append (block ⟨271,432⟩ ⟨203,324⟩ ⟨1927,3072⟩ "ODDDDIDIII" (by decide +kernel)) (
    block ⟨271,432⟩ ⟨1927,3072⟩ ⟨271,432⟩ "COHHHHH" (by decide +kernel)))
-- row 415 432 DDDIICOHODDIICOHCOHOHHHHIIII
private theorem c432_415 : Covers 415 432 := certified 415 432 208 216 (by decide) (
    CollatzOneOddWords.append (block ⟨415,432⟩ ⟨208,216⟩ ⟨4990,5184⟩ "DDDIICOHOD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨415,432⟩ ⟨4990,5184⟩ ⟨33680,34992⟩ "DIICOHCOHO" (by decide +kernel)) (
    block ⟨415,432⟩ ⟨33680,34992⟩ ⟨415,432⟩ "HHHHIIII" (by decide +kernel))))
theorem c144_127 : Covers 127 144 := three 127 144 c432_127 c432_271 c432_415
-- row 43 432 COH
private theorem c432_43 : Covers 43 432 := certified 43 432 19 192 (by decide) (
    block ⟨43,432⟩ ⟨19,192⟩ ⟨43,432⟩ "COH" (by decide +kernel))
-- row 187 432 DDDDDDDIICOHCOHHOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDII
private theorem c432_187 : Covers 187 432 := certified 187 432 94 216 (by decide) (
    CollatzOneOddWords.append (block ⟨187,432⟩ ⟨94,216⟩ ⟨16041,36864⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨187,432⟩ ⟨16041,36864⟩ ⟨68525,157464⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨187,432⟩ ⟨68525,157464⟩ ⟨4511,10368⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨187,432⟩ ⟨4511,10368⟩ ⟨2855,6561⟩ "ICOHHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨187,432⟩ ⟨2855,6561⟩ ⟨845,1944⟩ "IDIIIICOHH" (by decide +kernel)) (
    block ⟨187,432⟩ ⟨845,1944⟩ ⟨187,432⟩ "OHHIDII" (by decide +kernel)))))))
-- row 331 864 DIDII
private theorem c864_331 : Covers 331 864 := certified 331 864 280 729 (by decide) (
    block ⟨331,864⟩ ⟨280,729⟩ ⟨331,864⟩ "DIDII" (by decide +kernel))
-- row 763 864 DDIDDDDDIIDDIICOHOOHOHHOOOHHIDIIICOHHIDDIDIDIIICOHHHHHHH
private theorem c864_763 : Covers 763 864 := certified 763 864 644 729 (by decide) (
    CollatzOneOddWords.append (block ⟨763,864⟩ ⟨644,729⟩ ⟨24419,27648⟩ "DDIDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨763,864⟩ ⟨24419,27648⟩ ⟨109885,124416⟩ "DDIICOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨763,864⟩ ⟨109885,124416⟩ ⟨46358,52488⟩ "OHHOOOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨763,864⟩ ⟨46358,52488⟩ ⟨41204,46656⟩ "IIICOHHIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨763,864⟩ ⟨41204,46656⟩ ⟨48832,55296⟩ "IDIDIIICOH" (by decide +kernel)) (
    block ⟨763,864⟩ ⟨48832,55296⟩ ⟨763,864⟩ "HHHHHH" (by decide +kernel)))))))
private theorem c432_331 : Covers 331 432 := two 331 432 c864_331 c864_763
private theorem c144_43 : Covers 43 144 := three 43 144 c432_43 c432_187 c432_331
-- row 91 432 DDDIICOHCOHHOHHIDII
private theorem c432_91 : Covers 91 432 := certified 91 432 46 216 (by decide) (
    CollatzOneOddWords.append (block ⟨91,432⟩ ⟨46,216⟩ ⟨1652,7776⟩ "DDDIICOHCO" (by decide +kernel)) (
    block ⟨91,432⟩ ⟨1652,7776⟩ ⟨91,432⟩ "HHOHHIDII" (by decide +kernel)))
-- row 235 864 DIDII
private theorem c864_235 : Covers 235 864 := certified 235 864 199 729 (by decide) (
    block ⟨235,864⟩ ⟨199,729⟩ ⟨235,864⟩ "DIDII" (by decide +kernel))
-- row 667 864 DDDDDIICOHODDIICOHCOHOHHHHIIIICOHHIDDIDDDIICOHCOHHHHIDIDIDIICOHOHOHOHHHHIIDII
private theorem c864_667 : Covers 667 864 := certified 667 864 376 486 (by decide) (
    CollatzOneOddWords.append (block ⟨667,864⟩ ⟨376,486⟩ ⟨12031,15552⟩ "DDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨667,864⟩ ⟨12031,15552⟩ ⟨324842,419904⟩ "ODDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨667,864⟩ ⟨324842,419904⟩ ⟨3007,3888⟩ "HOHHHHIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨667,864⟩ ⟨3007,3888⟩ ⟨24052,31104⟩ "COHHIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨667,864⟩ ⟨24052,31104⟩ ⟨54116,69984⟩ "DIICOHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨667,864⟩ ⟨54116,69984⟩ ⟨14251,18432⟩ "HHIDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨667,864⟩ ⟨14251,18432⟩ ⟨6764,8748⟩ "COHOHOHOHH" (by decide +kernel)) (
    block ⟨667,864⟩ ⟨6764,8748⟩ ⟨667,864⟩ "HHIIDII" (by decide +kernel)))))))))
private theorem c432_235 : Covers 235 432 := two 235 432 c864_235 c864_667
-- row 379 864 DDIDDDIDIIICOHHHHH
private theorem c864_379 : Covers 379 864 := certified 379 864 320 729 (by decide) (
    CollatzOneOddWords.append (block ⟨379,864⟩ ⟨320,729⟩ ⟨4043,9216⟩ "DDIDDDIDII" (by decide +kernel)) (
    block ⟨379,864⟩ ⟨4043,9216⟩ ⟨379,864⟩ "ICOHHHHH" (by decide +kernel)))
-- row 811 864 DIDII
private theorem c864_811 : Covers 811 864 := certified 811 864 685 729 (by decide) (
    block ⟨811,864⟩ ⟨685,729⟩ ⟨811,864⟩ "DIDII" (by decide +kernel))
private theorem c432_379 : Covers 379 432 := two 379 432 c864_379 c864_811
private theorem c144_91 : Covers 91 144 := three 91 144 c432_91 c432_235 c432_379
-- row 139 432 OOH
private theorem c432_139 : Covers 139 432 := certified 139 432 123 384 (by decide) (
    block ⟨139,432⟩ ⟨123,384⟩ ⟨139,432⟩ "OOH" (by decide +kernel))
-- row 283 432 OOH
private theorem c432_283 : Covers 283 432 := certified 283 432 251 384 (by decide) (
    block ⟨283,432⟩ ⟨251,384⟩ ⟨283,432⟩ "OOH" (by decide +kernel))
-- row 427 432 OOH
private theorem c432_427 : Covers 427 432 := certified 427 432 379 384 (by decide) (
    block ⟨427,432⟩ ⟨379,384⟩ ⟨427,432⟩ "OOH" (by decide +kernel))
private theorem c144_139 : Covers 139 144 := three 139 144 c432_139 c432_283 c432_427
theorem c48_43 : Covers 43 48 := three 43 48 c144_43 c144_91 c144_139
-- row 1095 10368 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c10368_1095 : Covers 1095 10368 := certified 1095 10368 925 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨1095,10368⟩ ⟨925,8748⟩ ⟨52617,497664⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1095,10368⟩ ⟨52617,497664⟩ ⟨22197,209952⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1095,10368⟩ ⟨22197,209952⟩ ⟨2465,23328⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨1095,10368⟩ ⟨2465,23328⟩ ⟨1095,10368⟩ "II" (by decide +kernel)))))
-- row 6279 10368 DDIDIII
private theorem c10368_6279 : Covers 6279 10368 := certified 6279 10368 3974 6561 (by decide) (
    block ⟨6279,10368⟩ ⟨3974,6561⟩ ⟨6279,10368⟩ "DDIDIII" (by decide +kernel))
private theorem c5184_1095 : Covers 1095 5184 := two 1095 5184 c10368_1095 c10368_6279
-- row 3687 5184 ODDDDIIDIDDDDIICOHOOOOHHHOHHHHIIDIDDDDDIDIDIIICOHHHHHHHOHHI
private theorem c5184_3687 : Covers 3687 5184 := certified 3687 5184 3111 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨3687,5184⟩ ⟨3111,4374⟩ ⟨88498,124416⟩ "ODDDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3687,5184⟩ ⟨88498,124416⟩ ⟨1592963,2239488⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3687,5184⟩ ⟨1592963,2239488⟩ ⟨42002,59049⟩ "OOHHHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3687,5184⟩ ⟨42002,59049⟩ ⟨530965,746496⟩ "IIDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3687,5184⟩ ⟨530965,746496⟩ ⟨471968,663552⟩ "DIDIIICOHH" (by decide +kernel)) (
    block ⟨3687,5184⟩ ⟨471968,663552⟩ ⟨3687,5184⟩ "HHHHHOHHI" (by decide +kernel)))))))
private theorem c2592_1095 : Covers 1095 2592 := two 1095 2592 c5184_1095 c5184_3687
-- row 2391 2592 DDIII
private theorem c2592_2391 : Covers 2391 2592 := certified 2391 2592 2018 2187 (by decide) (
    block ⟨2391,2592⟩ ⟨2018,2187⟩ ⟨2391,2592⟩ "DDIII" (by decide +kernel))
theorem c1296_1095 : Covers 1095 1296 := two 1095 1296 c2592_1095 c2592_2391
-- row 11 432 O
private theorem c432_11 : Covers 11 432 := certified 11 432 7 288 (by decide) (
    block ⟨11,432⟩ ⟨7,288⟩ ⟨11,432⟩ "O" (by decide +kernel))
-- row 155 432 O
private theorem c432_155 : Covers 155 432 := certified 155 432 103 288 (by decide) (
    block ⟨155,432⟩ ⟨103,288⟩ ⟨155,432⟩ "O" (by decide +kernel))
-- row 299 432 O
private theorem c432_299 : Covers 299 432 := certified 299 432 199 288 (by decide) (
    block ⟨299,432⟩ ⟨199,288⟩ ⟨299,432⟩ "O" (by decide +kernel))
private theorem c144_11 : Covers 11 144 := three 11 144 c432_11 c432_155 c432_299
-- row 59 432 O
private theorem c432_59 : Covers 59 432 := certified 59 432 39 288 (by decide) (
    block ⟨59,432⟩ ⟨39,288⟩ ⟨59,432⟩ "O" (by decide +kernel))
-- row 203 432 O
private theorem c432_203 : Covers 203 432 := certified 203 432 135 288 (by decide) (
    block ⟨203,432⟩ ⟨135,288⟩ ⟨203,432⟩ "O" (by decide +kernel))
-- row 347 432 O
private theorem c432_347 : Covers 347 432 := certified 347 432 231 288 (by decide) (
    block ⟨347,432⟩ ⟨231,288⟩ ⟨347,432⟩ "O" (by decide +kernel))
private theorem c144_59 : Covers 59 144 := three 59 144 c432_59 c432_203 c432_347
-- row 107 432 O
private theorem c432_107 : Covers 107 432 := certified 107 432 71 288 (by decide) (
    block ⟨107,432⟩ ⟨71,288⟩ ⟨107,432⟩ "O" (by decide +kernel))
-- row 251 432 O
private theorem c432_251 : Covers 251 432 := certified 251 432 167 288 (by decide) (
    block ⟨251,432⟩ ⟨167,288⟩ ⟨251,432⟩ "O" (by decide +kernel))
-- row 395 432 O
private theorem c432_395 : Covers 395 432 := certified 395 432 263 288 (by decide) (
    block ⟨395,432⟩ ⟨263,288⟩ ⟨395,432⟩ "O" (by decide +kernel))
private theorem c144_107 : Covers 107 144 := three 107 144 c432_107 c432_251 c432_395
theorem c48_11 : Covers 11 48 := three 11 48 c144_11 c144_59 c144_107
-- row 2175 3888 DDDDIDIICOHOHCOHHIDDIDDDIIDDIICOHOOHOHHOHHICOHOHHHHIIII
theorem c3888_2175 : Covers 2175 3888 := certified 2175 3888 1088 1944 (by decide) (
    CollatzOneOddWords.append (block ⟨2175,3888⟩ ⟨1088,1944⟩ ⟨46418,82944⟩ "DDDDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2175,3888⟩ ⟨46418,82944⟩ ⟨52220,93312⟩ "HOHCOHHIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2175,3888⟩ ⟨52220,93312⟩ ⟨220051,393216⟩ "IDDDIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2175,3888⟩ ⟨220051,393216⟩ ⟨313316,559872⟩ "COHOOHOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2175,3888⟩ ⟨313316,559872⟩ ⟨22030,39366⟩ "HHICOHOHHH" (by decide +kernel)) (
    block ⟨2175,3888⟩ ⟨22030,39366⟩ ⟨2175,3888⟩ "HIIII" (by decide +kernel)))))))
-- row 75 432 COHCOHHII
theorem c432_75 : Covers 75 432 := certified 75 432 67 384 (by decide) (
    block ⟨75,432⟩ ⟨67,384⟩ ⟨75,432⟩ "COHCOHHII" (by decide +kernel))
-- row 591 1728 ODDIIII
theorem c1728_591 : Covers 591 1728 := certified 591 1728 499 1458 (by decide) (
    block ⟨591,1728⟩ ⟨499,1458⟩ ⟨591,1728⟩ "ODDIIII" (by decide +kernel))
end CollatzOneOddTable
