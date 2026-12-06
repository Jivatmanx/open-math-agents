import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 2 432 D
private theorem c432_2 : Covers 2 432 := certified 2 432 1 216 (by decide) (
    block ⟨2,432⟩ ⟨1,216⟩ ⟨2,432⟩ "D" (by decide +kernel))
-- row 146 432 D
private theorem c432_146 : Covers 146 432 := certified 146 432 73 216 (by decide) (
    block ⟨146,432⟩ ⟨73,216⟩ ⟨146,432⟩ "D" (by decide +kernel))
-- row 290 432 D
private theorem c432_290 : Covers 290 432 := certified 290 432 145 216 (by decide) (
    block ⟨290,432⟩ ⟨145,216⟩ ⟨290,432⟩ "D" (by decide +kernel))
private theorem c144_2 : Covers 2 144 := three 2 144 c432_2 c432_146 c432_290
-- row 50 432 D
private theorem c432_50 : Covers 50 432 := certified 50 432 25 216 (by decide) (
    block ⟨50,432⟩ ⟨25,216⟩ ⟨50,432⟩ "D" (by decide +kernel))
-- row 194 432 D
private theorem c432_194 : Covers 194 432 := certified 194 432 97 216 (by decide) (
    block ⟨194,432⟩ ⟨97,216⟩ ⟨194,432⟩ "D" (by decide +kernel))
-- row 338 432 D
private theorem c432_338 : Covers 338 432 := certified 338 432 169 216 (by decide) (
    block ⟨338,432⟩ ⟨169,216⟩ ⟨338,432⟩ "D" (by decide +kernel))
private theorem c144_50 : Covers 50 144 := three 50 144 c432_50 c432_194 c432_338
-- row 98 432 D
private theorem c432_98 : Covers 98 432 := certified 98 432 49 216 (by decide) (
    block ⟨98,432⟩ ⟨49,216⟩ ⟨98,432⟩ "D" (by decide +kernel))
-- row 242 432 D
private theorem c432_242 : Covers 242 432 := certified 242 432 121 216 (by decide) (
    block ⟨242,432⟩ ⟨121,216⟩ ⟨242,432⟩ "D" (by decide +kernel))
-- row 386 432 D
private theorem c432_386 : Covers 386 432 := certified 386 432 193 216 (by decide) (
    block ⟨386,432⟩ ⟨193,216⟩ ⟨386,432⟩ "D" (by decide +kernel))
private theorem c144_98 : Covers 98 144 := three 98 144 c432_98 c432_242 c432_386
private theorem c48_2 : Covers 2 48 := three 2 48 c144_2 c144_50 c144_98
-- row 18 432 D
private theorem c432_18 : Covers 18 432 := certified 18 432 9 216 (by decide) (
    block ⟨18,432⟩ ⟨9,216⟩ ⟨18,432⟩ "D" (by decide +kernel))
-- row 162 432 D
private theorem c432_162 : Covers 162 432 := certified 162 432 81 216 (by decide) (
    block ⟨162,432⟩ ⟨81,216⟩ ⟨162,432⟩ "D" (by decide +kernel))
-- row 306 432 D
private theorem c432_306 : Covers 306 432 := certified 306 432 153 216 (by decide) (
    block ⟨306,432⟩ ⟨153,216⟩ ⟨306,432⟩ "D" (by decide +kernel))
private theorem c144_18 : Covers 18 144 := three 18 144 c432_18 c432_162 c432_306
-- row 66 432 D
private theorem c432_66 : Covers 66 432 := certified 66 432 33 216 (by decide) (
    block ⟨66,432⟩ ⟨33,216⟩ ⟨66,432⟩ "D" (by decide +kernel))
-- row 210 432 D
private theorem c432_210 : Covers 210 432 := certified 210 432 105 216 (by decide) (
    block ⟨210,432⟩ ⟨105,216⟩ ⟨210,432⟩ "D" (by decide +kernel))
-- row 354 432 D
private theorem c432_354 : Covers 354 432 := certified 354 432 177 216 (by decide) (
    block ⟨354,432⟩ ⟨177,216⟩ ⟨354,432⟩ "D" (by decide +kernel))
private theorem c144_66 : Covers 66 144 := three 66 144 c432_66 c432_210 c432_354
-- row 114 432 D
private theorem c432_114 : Covers 114 432 := certified 114 432 57 216 (by decide) (
    block ⟨114,432⟩ ⟨57,216⟩ ⟨114,432⟩ "D" (by decide +kernel))
-- row 258 432 D
private theorem c432_258 : Covers 258 432 := certified 258 432 129 216 (by decide) (
    block ⟨258,432⟩ ⟨129,216⟩ ⟨258,432⟩ "D" (by decide +kernel))
-- row 402 432 D
private theorem c432_402 : Covers 402 432 := certified 402 432 201 216 (by decide) (
    block ⟨402,432⟩ ⟨201,216⟩ ⟨402,432⟩ "D" (by decide +kernel))
private theorem c144_114 : Covers 114 144 := three 114 144 c432_114 c432_258 c432_402
private theorem c48_18 : Covers 18 48 := three 18 48 c144_18 c144_66 c144_114
-- row 34 432 D
private theorem c432_34 : Covers 34 432 := certified 34 432 17 216 (by decide) (
    block ⟨34,432⟩ ⟨17,216⟩ ⟨34,432⟩ "D" (by decide +kernel))
-- row 178 432 D
private theorem c432_178 : Covers 178 432 := certified 178 432 89 216 (by decide) (
    block ⟨178,432⟩ ⟨89,216⟩ ⟨178,432⟩ "D" (by decide +kernel))
-- row 322 432 D
private theorem c432_322 : Covers 322 432 := certified 322 432 161 216 (by decide) (
    block ⟨322,432⟩ ⟨161,216⟩ ⟨322,432⟩ "D" (by decide +kernel))
private theorem c144_34 : Covers 34 144 := three 34 144 c432_34 c432_178 c432_322
-- row 82 432 D
private theorem c432_82 : Covers 82 432 := certified 82 432 41 216 (by decide) (
    block ⟨82,432⟩ ⟨41,216⟩ ⟨82,432⟩ "D" (by decide +kernel))
-- row 226 432 D
private theorem c432_226 : Covers 226 432 := certified 226 432 113 216 (by decide) (
    block ⟨226,432⟩ ⟨113,216⟩ ⟨226,432⟩ "D" (by decide +kernel))
-- row 370 432 D
private theorem c432_370 : Covers 370 432 := certified 370 432 185 216 (by decide) (
    block ⟨370,432⟩ ⟨185,216⟩ ⟨370,432⟩ "D" (by decide +kernel))
private theorem c144_82 : Covers 82 144 := three 82 144 c432_82 c432_226 c432_370
-- row 130 432 D
private theorem c432_130 : Covers 130 432 := certified 130 432 65 216 (by decide) (
    block ⟨130,432⟩ ⟨65,216⟩ ⟨130,432⟩ "D" (by decide +kernel))
-- row 274 432 D
private theorem c432_274 : Covers 274 432 := certified 274 432 137 216 (by decide) (
    block ⟨274,432⟩ ⟨137,216⟩ ⟨274,432⟩ "D" (by decide +kernel))
-- row 418 432 D
private theorem c432_418 : Covers 418 432 := certified 418 432 209 216 (by decide) (
    block ⟨418,432⟩ ⟨209,216⟩ ⟨418,432⟩ "D" (by decide +kernel))
private theorem c144_130 : Covers 130 144 := three 130 144 c432_130 c432_274 c432_418
private theorem c48_34 : Covers 34 48 := three 34 48 c144_34 c144_82 c144_130
private theorem c16_2 : Covers 2 16 := three 2 16 c48_2 c48_18 c48_34
-- row 10 432 D
private theorem c432_10 : Covers 10 432 := certified 10 432 5 216 (by decide) (
    block ⟨10,432⟩ ⟨5,216⟩ ⟨10,432⟩ "D" (by decide +kernel))
-- row 154 432 D
private theorem c432_154 : Covers 154 432 := certified 154 432 77 216 (by decide) (
    block ⟨154,432⟩ ⟨77,216⟩ ⟨154,432⟩ "D" (by decide +kernel))
-- row 298 432 D
private theorem c432_298 : Covers 298 432 := certified 298 432 149 216 (by decide) (
    block ⟨298,432⟩ ⟨149,216⟩ ⟨298,432⟩ "D" (by decide +kernel))
private theorem c144_10 : Covers 10 144 := three 10 144 c432_10 c432_154 c432_298
-- row 58 432 D
private theorem c432_58 : Covers 58 432 := certified 58 432 29 216 (by decide) (
    block ⟨58,432⟩ ⟨29,216⟩ ⟨58,432⟩ "D" (by decide +kernel))
-- row 202 432 D
private theorem c432_202 : Covers 202 432 := certified 202 432 101 216 (by decide) (
    block ⟨202,432⟩ ⟨101,216⟩ ⟨202,432⟩ "D" (by decide +kernel))
-- row 346 432 D
private theorem c432_346 : Covers 346 432 := certified 346 432 173 216 (by decide) (
    block ⟨346,432⟩ ⟨173,216⟩ ⟨346,432⟩ "D" (by decide +kernel))
private theorem c144_58 : Covers 58 144 := three 58 144 c432_58 c432_202 c432_346
-- row 106 432 D
private theorem c432_106 : Covers 106 432 := certified 106 432 53 216 (by decide) (
    block ⟨106,432⟩ ⟨53,216⟩ ⟨106,432⟩ "D" (by decide +kernel))
-- row 250 432 D
private theorem c432_250 : Covers 250 432 := certified 250 432 125 216 (by decide) (
    block ⟨250,432⟩ ⟨125,216⟩ ⟨250,432⟩ "D" (by decide +kernel))
-- row 394 432 D
private theorem c432_394 : Covers 394 432 := certified 394 432 197 216 (by decide) (
    block ⟨394,432⟩ ⟨197,216⟩ ⟨394,432⟩ "D" (by decide +kernel))
private theorem c144_106 : Covers 106 144 := three 106 144 c432_106 c432_250 c432_394
private theorem c48_10 : Covers 10 48 := three 10 48 c144_10 c144_58 c144_106
-- row 26 432 D
private theorem c432_26 : Covers 26 432 := certified 26 432 13 216 (by decide) (
    block ⟨26,432⟩ ⟨13,216⟩ ⟨26,432⟩ "D" (by decide +kernel))
-- row 170 432 D
private theorem c432_170 : Covers 170 432 := certified 170 432 85 216 (by decide) (
    block ⟨170,432⟩ ⟨85,216⟩ ⟨170,432⟩ "D" (by decide +kernel))
-- row 314 432 D
private theorem c432_314 : Covers 314 432 := certified 314 432 157 216 (by decide) (
    block ⟨314,432⟩ ⟨157,216⟩ ⟨314,432⟩ "D" (by decide +kernel))
private theorem c144_26 : Covers 26 144 := three 26 144 c432_26 c432_170 c432_314
-- row 74 432 D
private theorem c432_74 : Covers 74 432 := certified 74 432 37 216 (by decide) (
    block ⟨74,432⟩ ⟨37,216⟩ ⟨74,432⟩ "D" (by decide +kernel))
-- row 218 432 D
private theorem c432_218 : Covers 218 432 := certified 218 432 109 216 (by decide) (
    block ⟨218,432⟩ ⟨109,216⟩ ⟨218,432⟩ "D" (by decide +kernel))
-- row 362 432 D
private theorem c432_362 : Covers 362 432 := certified 362 432 181 216 (by decide) (
    block ⟨362,432⟩ ⟨181,216⟩ ⟨362,432⟩ "D" (by decide +kernel))
private theorem c144_74 : Covers 74 144 := three 74 144 c432_74 c432_218 c432_362
-- row 122 432 D
private theorem c432_122 : Covers 122 432 := certified 122 432 61 216 (by decide) (
    block ⟨122,432⟩ ⟨61,216⟩ ⟨122,432⟩ "D" (by decide +kernel))
-- row 266 432 D
private theorem c432_266 : Covers 266 432 := certified 266 432 133 216 (by decide) (
    block ⟨266,432⟩ ⟨133,216⟩ ⟨266,432⟩ "D" (by decide +kernel))
-- row 410 432 D
private theorem c432_410 : Covers 410 432 := certified 410 432 205 216 (by decide) (
    block ⟨410,432⟩ ⟨205,216⟩ ⟨410,432⟩ "D" (by decide +kernel))
private theorem c144_122 : Covers 122 144 := three 122 144 c432_122 c432_266 c432_410
private theorem c48_26 : Covers 26 48 := three 26 48 c144_26 c144_74 c144_122
-- row 42 432 D
private theorem c432_42 : Covers 42 432 := certified 42 432 21 216 (by decide) (
    block ⟨42,432⟩ ⟨21,216⟩ ⟨42,432⟩ "D" (by decide +kernel))
-- row 186 432 D
private theorem c432_186 : Covers 186 432 := certified 186 432 93 216 (by decide) (
    block ⟨186,432⟩ ⟨93,216⟩ ⟨186,432⟩ "D" (by decide +kernel))
-- row 330 432 D
private theorem c432_330 : Covers 330 432 := certified 330 432 165 216 (by decide) (
    block ⟨330,432⟩ ⟨165,216⟩ ⟨330,432⟩ "D" (by decide +kernel))
private theorem c144_42 : Covers 42 144 := three 42 144 c432_42 c432_186 c432_330
-- row 90 432 D
private theorem c432_90 : Covers 90 432 := certified 90 432 45 216 (by decide) (
    block ⟨90,432⟩ ⟨45,216⟩ ⟨90,432⟩ "D" (by decide +kernel))
-- row 234 432 D
private theorem c432_234 : Covers 234 432 := certified 234 432 117 216 (by decide) (
    block ⟨234,432⟩ ⟨117,216⟩ ⟨234,432⟩ "D" (by decide +kernel))
-- row 378 432 D
private theorem c432_378 : Covers 378 432 := certified 378 432 189 216 (by decide) (
    block ⟨378,432⟩ ⟨189,216⟩ ⟨378,432⟩ "D" (by decide +kernel))
private theorem c144_90 : Covers 90 144 := three 90 144 c432_90 c432_234 c432_378
-- row 138 432 D
private theorem c432_138 : Covers 138 432 := certified 138 432 69 216 (by decide) (
    block ⟨138,432⟩ ⟨69,216⟩ ⟨138,432⟩ "D" (by decide +kernel))
-- row 282 432 D
private theorem c432_282 : Covers 282 432 := certified 282 432 141 216 (by decide) (
    block ⟨282,432⟩ ⟨141,216⟩ ⟨282,432⟩ "D" (by decide +kernel))
-- row 426 432 D
private theorem c432_426 : Covers 426 432 := certified 426 432 213 216 (by decide) (
    block ⟨426,432⟩ ⟨213,216⟩ ⟨426,432⟩ "D" (by decide +kernel))
private theorem c144_138 : Covers 138 144 := three 138 144 c432_138 c432_282 c432_426
private theorem c48_42 : Covers 42 48 := three 42 48 c144_42 c144_90 c144_138
private theorem c16_10 : Covers 10 16 := three 10 16 c48_10 c48_26 c48_42
private theorem c8_2 : Covers 2 8 := two 2 8 c16_2 c16_10
-- row 6 432 D
private theorem c432_6 : Covers 6 432 := certified 6 432 3 216 (by decide) (
    block ⟨6,432⟩ ⟨3,216⟩ ⟨6,432⟩ "D" (by decide +kernel))
-- row 150 432 D
private theorem c432_150 : Covers 150 432 := certified 150 432 75 216 (by decide) (
    block ⟨150,432⟩ ⟨75,216⟩ ⟨150,432⟩ "D" (by decide +kernel))
-- row 294 432 D
private theorem c432_294 : Covers 294 432 := certified 294 432 147 216 (by decide) (
    block ⟨294,432⟩ ⟨147,216⟩ ⟨294,432⟩ "D" (by decide +kernel))
private theorem c144_6 : Covers 6 144 := three 6 144 c432_6 c432_150 c432_294
-- row 54 432 D
private theorem c432_54 : Covers 54 432 := certified 54 432 27 216 (by decide) (
    block ⟨54,432⟩ ⟨27,216⟩ ⟨54,432⟩ "D" (by decide +kernel))
-- row 198 432 D
private theorem c432_198 : Covers 198 432 := certified 198 432 99 216 (by decide) (
    block ⟨198,432⟩ ⟨99,216⟩ ⟨198,432⟩ "D" (by decide +kernel))
-- row 342 432 D
private theorem c432_342 : Covers 342 432 := certified 342 432 171 216 (by decide) (
    block ⟨342,432⟩ ⟨171,216⟩ ⟨342,432⟩ "D" (by decide +kernel))
private theorem c144_54 : Covers 54 144 := three 54 144 c432_54 c432_198 c432_342
-- row 102 432 D
private theorem c432_102 : Covers 102 432 := certified 102 432 51 216 (by decide) (
    block ⟨102,432⟩ ⟨51,216⟩ ⟨102,432⟩ "D" (by decide +kernel))
-- row 246 432 D
private theorem c432_246 : Covers 246 432 := certified 246 432 123 216 (by decide) (
    block ⟨246,432⟩ ⟨123,216⟩ ⟨246,432⟩ "D" (by decide +kernel))
-- row 390 432 D
private theorem c432_390 : Covers 390 432 := certified 390 432 195 216 (by decide) (
    block ⟨390,432⟩ ⟨195,216⟩ ⟨390,432⟩ "D" (by decide +kernel))
private theorem c144_102 : Covers 102 144 := three 102 144 c432_102 c432_246 c432_390
private theorem c48_6 : Covers 6 48 := three 6 48 c144_6 c144_54 c144_102
-- row 22 432 D
private theorem c432_22 : Covers 22 432 := certified 22 432 11 216 (by decide) (
    block ⟨22,432⟩ ⟨11,216⟩ ⟨22,432⟩ "D" (by decide +kernel))
-- row 166 432 D
private theorem c432_166 : Covers 166 432 := certified 166 432 83 216 (by decide) (
    block ⟨166,432⟩ ⟨83,216⟩ ⟨166,432⟩ "D" (by decide +kernel))
-- row 310 432 D
private theorem c432_310 : Covers 310 432 := certified 310 432 155 216 (by decide) (
    block ⟨310,432⟩ ⟨155,216⟩ ⟨310,432⟩ "D" (by decide +kernel))
private theorem c144_22 : Covers 22 144 := three 22 144 c432_22 c432_166 c432_310
-- row 70 432 D
private theorem c432_70 : Covers 70 432 := certified 70 432 35 216 (by decide) (
    block ⟨70,432⟩ ⟨35,216⟩ ⟨70,432⟩ "D" (by decide +kernel))
-- row 214 432 D
private theorem c432_214 : Covers 214 432 := certified 214 432 107 216 (by decide) (
    block ⟨214,432⟩ ⟨107,216⟩ ⟨214,432⟩ "D" (by decide +kernel))
-- row 358 432 D
private theorem c432_358 : Covers 358 432 := certified 358 432 179 216 (by decide) (
    block ⟨358,432⟩ ⟨179,216⟩ ⟨358,432⟩ "D" (by decide +kernel))
private theorem c144_70 : Covers 70 144 := three 70 144 c432_70 c432_214 c432_358
-- row 118 432 D
private theorem c432_118 : Covers 118 432 := certified 118 432 59 216 (by decide) (
    block ⟨118,432⟩ ⟨59,216⟩ ⟨118,432⟩ "D" (by decide +kernel))
-- row 262 432 D
private theorem c432_262 : Covers 262 432 := certified 262 432 131 216 (by decide) (
    block ⟨262,432⟩ ⟨131,216⟩ ⟨262,432⟩ "D" (by decide +kernel))
-- row 406 432 D
private theorem c432_406 : Covers 406 432 := certified 406 432 203 216 (by decide) (
    block ⟨406,432⟩ ⟨203,216⟩ ⟨406,432⟩ "D" (by decide +kernel))
private theorem c144_118 : Covers 118 144 := three 118 144 c432_118 c432_262 c432_406
private theorem c48_22 : Covers 22 48 := three 22 48 c144_22 c144_70 c144_118
-- row 38 432 D
private theorem c432_38 : Covers 38 432 := certified 38 432 19 216 (by decide) (
    block ⟨38,432⟩ ⟨19,216⟩ ⟨38,432⟩ "D" (by decide +kernel))
-- row 182 432 D
private theorem c432_182 : Covers 182 432 := certified 182 432 91 216 (by decide) (
    block ⟨182,432⟩ ⟨91,216⟩ ⟨182,432⟩ "D" (by decide +kernel))
-- row 326 432 D
private theorem c432_326 : Covers 326 432 := certified 326 432 163 216 (by decide) (
    block ⟨326,432⟩ ⟨163,216⟩ ⟨326,432⟩ "D" (by decide +kernel))
private theorem c144_38 : Covers 38 144 := three 38 144 c432_38 c432_182 c432_326
-- row 86 432 D
private theorem c432_86 : Covers 86 432 := certified 86 432 43 216 (by decide) (
    block ⟨86,432⟩ ⟨43,216⟩ ⟨86,432⟩ "D" (by decide +kernel))
-- row 230 432 D
private theorem c432_230 : Covers 230 432 := certified 230 432 115 216 (by decide) (
    block ⟨230,432⟩ ⟨115,216⟩ ⟨230,432⟩ "D" (by decide +kernel))
-- row 374 432 D
private theorem c432_374 : Covers 374 432 := certified 374 432 187 216 (by decide) (
    block ⟨374,432⟩ ⟨187,216⟩ ⟨374,432⟩ "D" (by decide +kernel))
private theorem c144_86 : Covers 86 144 := three 86 144 c432_86 c432_230 c432_374
-- row 134 432 D
private theorem c432_134 : Covers 134 432 := certified 134 432 67 216 (by decide) (
    block ⟨134,432⟩ ⟨67,216⟩ ⟨134,432⟩ "D" (by decide +kernel))
-- row 278 432 D
private theorem c432_278 : Covers 278 432 := certified 278 432 139 216 (by decide) (
    block ⟨278,432⟩ ⟨139,216⟩ ⟨278,432⟩ "D" (by decide +kernel))
-- row 422 432 D
private theorem c432_422 : Covers 422 432 := certified 422 432 211 216 (by decide) (
    block ⟨422,432⟩ ⟨211,216⟩ ⟨422,432⟩ "D" (by decide +kernel))
private theorem c144_134 : Covers 134 144 := three 134 144 c432_134 c432_278 c432_422
private theorem c48_38 : Covers 38 48 := three 38 48 c144_38 c144_86 c144_134
private theorem c16_6 : Covers 6 16 := three 6 16 c48_6 c48_22 c48_38
-- row 14 432 D
private theorem c432_14 : Covers 14 432 := certified 14 432 7 216 (by decide) (
    block ⟨14,432⟩ ⟨7,216⟩ ⟨14,432⟩ "D" (by decide +kernel))
-- row 158 432 D
private theorem c432_158 : Covers 158 432 := certified 158 432 79 216 (by decide) (
    block ⟨158,432⟩ ⟨79,216⟩ ⟨158,432⟩ "D" (by decide +kernel))
-- row 302 432 D
private theorem c432_302 : Covers 302 432 := certified 302 432 151 216 (by decide) (
    block ⟨302,432⟩ ⟨151,216⟩ ⟨302,432⟩ "D" (by decide +kernel))
private theorem c144_14 : Covers 14 144 := three 14 144 c432_14 c432_158 c432_302
-- row 62 432 D
private theorem c432_62 : Covers 62 432 := certified 62 432 31 216 (by decide) (
    block ⟨62,432⟩ ⟨31,216⟩ ⟨62,432⟩ "D" (by decide +kernel))
-- row 206 432 D
private theorem c432_206 : Covers 206 432 := certified 206 432 103 216 (by decide) (
    block ⟨206,432⟩ ⟨103,216⟩ ⟨206,432⟩ "D" (by decide +kernel))
-- row 350 432 D
private theorem c432_350 : Covers 350 432 := certified 350 432 175 216 (by decide) (
    block ⟨350,432⟩ ⟨175,216⟩ ⟨350,432⟩ "D" (by decide +kernel))
private theorem c144_62 : Covers 62 144 := three 62 144 c432_62 c432_206 c432_350
-- row 110 432 D
private theorem c432_110 : Covers 110 432 := certified 110 432 55 216 (by decide) (
    block ⟨110,432⟩ ⟨55,216⟩ ⟨110,432⟩ "D" (by decide +kernel))
-- row 254 432 D
private theorem c432_254 : Covers 254 432 := certified 254 432 127 216 (by decide) (
    block ⟨254,432⟩ ⟨127,216⟩ ⟨254,432⟩ "D" (by decide +kernel))
-- row 398 432 D
private theorem c432_398 : Covers 398 432 := certified 398 432 199 216 (by decide) (
    block ⟨398,432⟩ ⟨199,216⟩ ⟨398,432⟩ "D" (by decide +kernel))
private theorem c144_110 : Covers 110 144 := three 110 144 c432_110 c432_254 c432_398
private theorem c48_14 : Covers 14 48 := three 14 48 c144_14 c144_62 c144_110
-- row 30 432 D
private theorem c432_30 : Covers 30 432 := certified 30 432 15 216 (by decide) (
    block ⟨30,432⟩ ⟨15,216⟩ ⟨30,432⟩ "D" (by decide +kernel))
-- row 174 432 D
private theorem c432_174 : Covers 174 432 := certified 174 432 87 216 (by decide) (
    block ⟨174,432⟩ ⟨87,216⟩ ⟨174,432⟩ "D" (by decide +kernel))
-- row 318 432 D
private theorem c432_318 : Covers 318 432 := certified 318 432 159 216 (by decide) (
    block ⟨318,432⟩ ⟨159,216⟩ ⟨318,432⟩ "D" (by decide +kernel))
private theorem c144_30 : Covers 30 144 := three 30 144 c432_30 c432_174 c432_318
-- row 78 432 D
private theorem c432_78 : Covers 78 432 := certified 78 432 39 216 (by decide) (
    block ⟨78,432⟩ ⟨39,216⟩ ⟨78,432⟩ "D" (by decide +kernel))
-- row 222 432 D
private theorem c432_222 : Covers 222 432 := certified 222 432 111 216 (by decide) (
    block ⟨222,432⟩ ⟨111,216⟩ ⟨222,432⟩ "D" (by decide +kernel))
-- row 366 432 D
private theorem c432_366 : Covers 366 432 := certified 366 432 183 216 (by decide) (
    block ⟨366,432⟩ ⟨183,216⟩ ⟨366,432⟩ "D" (by decide +kernel))
private theorem c144_78 : Covers 78 144 := three 78 144 c432_78 c432_222 c432_366
-- row 126 432 D
private theorem c432_126 : Covers 126 432 := certified 126 432 63 216 (by decide) (
    block ⟨126,432⟩ ⟨63,216⟩ ⟨126,432⟩ "D" (by decide +kernel))
-- row 270 432 D
private theorem c432_270 : Covers 270 432 := certified 270 432 135 216 (by decide) (
    block ⟨270,432⟩ ⟨135,216⟩ ⟨270,432⟩ "D" (by decide +kernel))
-- row 414 432 D
private theorem c432_414 : Covers 414 432 := certified 414 432 207 216 (by decide) (
    block ⟨414,432⟩ ⟨207,216⟩ ⟨414,432⟩ "D" (by decide +kernel))
private theorem c144_126 : Covers 126 144 := three 126 144 c432_126 c432_270 c432_414
private theorem c48_30 : Covers 30 48 := three 30 48 c144_30 c144_78 c144_126
-- row 46 432 D
private theorem c432_46 : Covers 46 432 := certified 46 432 23 216 (by decide) (
    block ⟨46,432⟩ ⟨23,216⟩ ⟨46,432⟩ "D" (by decide +kernel))
-- row 190 432 D
private theorem c432_190 : Covers 190 432 := certified 190 432 95 216 (by decide) (
    block ⟨190,432⟩ ⟨95,216⟩ ⟨190,432⟩ "D" (by decide +kernel))
-- row 334 432 D
private theorem c432_334 : Covers 334 432 := certified 334 432 167 216 (by decide) (
    block ⟨334,432⟩ ⟨167,216⟩ ⟨334,432⟩ "D" (by decide +kernel))
private theorem c144_46 : Covers 46 144 := three 46 144 c432_46 c432_190 c432_334
-- row 94 432 D
private theorem c432_94 : Covers 94 432 := certified 94 432 47 216 (by decide) (
    block ⟨94,432⟩ ⟨47,216⟩ ⟨94,432⟩ "D" (by decide +kernel))
-- row 238 432 D
private theorem c432_238 : Covers 238 432 := certified 238 432 119 216 (by decide) (
    block ⟨238,432⟩ ⟨119,216⟩ ⟨238,432⟩ "D" (by decide +kernel))
-- row 382 432 D
private theorem c432_382 : Covers 382 432 := certified 382 432 191 216 (by decide) (
    block ⟨382,432⟩ ⟨191,216⟩ ⟨382,432⟩ "D" (by decide +kernel))
private theorem c144_94 : Covers 94 144 := three 94 144 c432_94 c432_238 c432_382
-- row 142 432 D
private theorem c432_142 : Covers 142 432 := certified 142 432 71 216 (by decide) (
    block ⟨142,432⟩ ⟨71,216⟩ ⟨142,432⟩ "D" (by decide +kernel))
-- row 286 432 D
private theorem c432_286 : Covers 286 432 := certified 286 432 143 216 (by decide) (
    block ⟨286,432⟩ ⟨143,216⟩ ⟨286,432⟩ "D" (by decide +kernel))
-- row 430 432 D
private theorem c432_430 : Covers 430 432 := certified 430 432 215 216 (by decide) (
    block ⟨430,432⟩ ⟨215,216⟩ ⟨430,432⟩ "D" (by decide +kernel))
private theorem c144_142 : Covers 142 144 := three 142 144 c432_142 c432_286 c432_430
private theorem c48_46 : Covers 46 48 := three 46 48 c144_46 c144_94 c144_142
private theorem c16_14 : Covers 14 16 := three 14 16 c48_14 c48_30 c48_46
private theorem c8_6 : Covers 6 8 := two 6 8 c16_6 c16_14
theorem c4_2 : Covers 2 4 := two 2 4 c8_2 c8_6
-- row 223 864 ODDDDDDIIDDIICOHOOHOHHOOOOHHIDIIIICOHHIDDIDIDIIICOHHHHHHH
private theorem c864_223 : Covers 223 864 := certified 223 864 167 648 (by decide) (
    CollatzOneOddWords.append (block ⟨223,864⟩ ⟨167,648⟩ ⟨14278,55296⟩ "ODDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨223,864⟩ ⟨14278,55296⟩ ⟨48188,186624⟩ "DIICOHOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨223,864⟩ ⟨48188,186624⟩ ⟨20330,78732⟩ "HHOOOOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨223,864⟩ ⟨20330,78732⟩ ⟨6022,23328⟩ "IIIICOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨223,864⟩ ⟨6022,23328⟩ ⟨28544,110592⟩ "DIDIDIIICO" (by decide +kernel)) (
    block ⟨223,864⟩ ⟨28544,110592⟩ ⟨223,864⟩ "HHHHHHH" (by decide +kernel)))))))
-- row 655 1728 ODDIIII
private theorem c1728_655 : Covers 655 1728 := certified 655 1728 553 1458 (by decide) (
    block ⟨655,1728⟩ ⟨553,1458⟩ ⟨655,1728⟩ "ODDIIII" (by decide +kernel))
-- row 1519 15552 ODDDDIDIDDIDIIICOHHHHHOHOOHHI
private theorem c15552_1519 : Covers 1519 15552 := certified 1519 15552 1139 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨1519,15552⟩ ⟨1139,11664⟩ ⟨97220,995328⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1519,15552⟩ ⟨97220,995328⟩ ⟨21604,221184⟩ "IDIIICOHHH" (by decide +kernel)) (
    block ⟨1519,15552⟩ ⟨21604,221184⟩ ⟨1519,15552⟩ "HHOHOOHHI" (by decide +kernel))))
-- row 6703 15552 DDDIICOHCOHHHCOHHOOOHHIDIIII
private theorem c15552_6703 : Covers 6703 15552 := certified 6703 15552 5959 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨6703,15552⟩ ⟨5959,13824⟩ ⟨214520,497664⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6703,15552⟩ ⟨214520,497664⟩ ⟨101816,236196⟩ "HHHCOHHOOO" (by decide +kernel)) (
    block ⟨6703,15552⟩ ⟨101816,236196⟩ ⟨6703,15552⟩ "HHIDIIII" (by decide +kernel))))
-- row 11887 15552 DDIDDDIICOHCOHHHHOHHI
private theorem c15552_11887 : Covers 11887 15552 := certified 11887 15552 7925 10368 (by decide) (
    CollatzOneOddWords.append (block ⟨11887,15552⟩ ⟨7925,10368⟩ ⟨338126,442368⟩ "DDIDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11887,15552⟩ ⟨338126,442368⟩ ⟨17831,23328⟩ "HCOHHHHOHH" (by decide +kernel)) (
    block ⟨11887,15552⟩ ⟨17831,23328⟩ ⟨11887,15552⟩ "I" (by decide +kernel))))
private theorem c5184_1519 : Covers 1519 5184 := three 1519 5184 c15552_1519 c15552_6703 c15552_11887
-- row 3247 15552 DDIDIICOHOHOOHHI
private theorem c15552_3247 : Covers 3247 15552 := certified 3247 15552 2165 10368 (by decide) (
    CollatzOneOddWords.append (block ⟨3247,15552⟩ ⟨2165,10368⟩ ⟨17318,82944⟩ "DDIDIICOHO" (by decide +kernel)) (
    block ⟨3247,15552⟩ ⟨17318,82944⟩ ⟨3247,15552⟩ "HOOHHI" (by decide +kernel)))
-- row 8431 139968 DDIDIDDIDIICOHOHOOHHHOOHHI
private theorem c139968_8431 : Covers 8431 139968 := certified 8431 139968 5621 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨8431,139968⟩ ⟨5621,93312⟩ ⟨71057,1179648⟩ "DDIDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8431,139968⟩ ⟨71057,1179648⟩ ⟨44966,746496⟩ "ICOHOHOOHH" (by decide +kernel)) (
    block ⟨8431,139968⟩ ⟨44966,746496⟩ ⟨8431,139968⟩ "HOOHHI" (by decide +kernel))))
-- row 55087 139968 CODDDDIIIDIDDDIICOHOOOHOHOOHHICOHOHHHHIIIICOHHOOOHHIDIIII
private theorem c139968_55087 : Covers 55087 139968 := certified 55087 139968 48967 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨55087,139968⟩ ⟨48967,124416⟩ ⟨2089262,5308416⟩ "CODDDDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55087,139968⟩ ⟨2089262,5308416⟩ ⟨16714091,42467328⟩ "IDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55087,139968⟩ ⟨16714091,42467328⟩ ⟨5288443,13436928⟩ "OOHOHOOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55087,139968⟩ ⟨5288443,13436928⟩ ⟨495791,1259712⟩ "COHOHHHHII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨55087,139968⟩ ⟨495791,1259712⟩ ⟨418324,1062882⟩ "IICOHHOOOH" (by decide +kernel)) (
    block ⟨55087,139968⟩ ⟨418324,1062882⟩ ⟨55087,139968⟩ "HIDIIII" (by decide +kernel)))))))
-- row 101743 139968 ODDIIDDDIDDDIICOHOOOHOOHHICOHHOOOOOOOHHIDIIIIIIIIDDDIICOHOOOHHICOHOHHHHHHIDIIII
private theorem c139968_101743 : Covers 101743 139968 := certified 101743 139968 90439 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨101743,139968⟩ ⟨90439,124416⟩ ⟨2572490,3538944⟩ "ODDIIDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101743,139968⟩ ⟨2572490,3538944⟩ ⟨34728614,47775744⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101743,139968⟩ ⟨34728614,47775744⟩ ⟨7325567,10077696⟩ "HOOHHICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101743,139968⟩ ⟨7325567,10077696⟩ ⟨20860699,28697814⟩ "OOOOOOOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101743,139968⟩ ⟨20860699,28697814⟩ ⟨3255806,4478976⟩ "DIIIIIIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101743,139968⟩ ⟨3255806,4478976⟩ ⟨43953380,60466176⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨101743,139968⟩ ⟨43953380,60466176⟩ ⟨3090472,4251528⟩ "HHICOHOHHH" (by decide +kernel)) (
    block ⟨101743,139968⟩ ⟨3090472,4251528⟩ ⟨101743,139968⟩ "HHHIDIIII" (by decide +kernel)))))))))
private theorem c46656_8431 : Covers 8431 46656 := three 8431 46656 c139968_8431 c139968_55087 c139968_101743
-- row 23983 46656 ODDDDDDIIIDDDIDIIICOHHHHHOOHHHOOHHI
private theorem c46656_23983 : Covers 23983 46656 := certified 23983 46656 17987 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨23983,46656⟩ ⟨17987,34992⟩ ⟨511639,995328⟩ "ODDDDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23983,46656⟩ ⟨511639,995328⟩ ⟨7276640,14155776⟩ "DDDIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23983,46656⟩ ⟨7276640,14155776⟩ ⟨63955,124416⟩ "HHHHHOOHHH" (by decide +kernel)) (
    block ⟨23983,46656⟩ ⟨63955,124416⟩ ⟨23983,46656⟩ "OOHHI" (by decide +kernel)))))
-- row 39535 46656 DDDIDIICOHOHCOHHHCOHHOOOHHIDIIII
private theorem c46656_39535 : Covers 39535 46656 := certified 39535 46656 35143 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨39535,46656⟩ ⟨35143,41472⟩ ⟨374857,442368⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨39535,46656⟩ ⟨374857,442368⟩ ⟨355822,419904⟩ "OHCOHHHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨39535,46656⟩ ⟨355822,419904⟩ ⟨88955,104976⟩ "HOOOHHIDII" (by decide +kernel)) (
    block ⟨39535,46656⟩ ⟨88955,104976⟩ ⟨39535,46656⟩ "II" (by decide +kernel)))))
private theorem c15552_8431 : Covers 8431 15552 := three 8431 15552 c46656_8431 c46656_23983 c46656_39535
-- row 13615 15552 ODDDDDDIIIDDDIDIICOHOHOOOHHICOHHHHICOHHIDDIDIDIIICOHHHHHHH
private theorem c15552_13615 : Covers 13615 15552 := certified 13615 15552 10211 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨13615,15552⟩ ⟨10211,11664⟩ ⟨290455,331776⟩ "ODDDDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13615,15552⟩ ⟨290455,331776⟩ ⟨3098185,3538944⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13615,15552⟩ ⟨3098185,3538944⟩ ⟨5881712,6718464⟩ "OHOOOHHICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13615,15552⟩ ⟨5881712,6718464⟩ ⟨183803,209952⟩ "HHHHICOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13615,15552⟩ ⟨183803,209952⟩ ⟨1161813,1327104⟩ "DDIDIDIIIC" (by decide +kernel)) (
    block ⟨13615,15552⟩ ⟨1161813,1327104⟩ ⟨13615,15552⟩ "OHHHHHHH" (by decide +kernel)))))))
private theorem c5184_3247 : Covers 3247 5184 := three 3247 5184 c15552_3247 c15552_8431 c15552_13615
-- row 4975 5184 CODDIDIICOHODDIICOHOOOHHICOHOHHHHHHIDIIII
private theorem c5184_4975 : Covers 4975 5184 := certified 4975 5184 4423 4608 (by decide) (
    CollatzOneOddWords.append (block ⟨4975,5184⟩ ⟨4423,4608⟩ ⟨212306,221184⟩ "CODDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4975,5184⟩ ⟨212306,221184⟩ ⟨955379,995328⟩ "HODDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4975,5184⟩ ⟨955379,995328⟩ ⟨604576,629856⟩ "OOHHICOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4975,5184⟩ ⟨604576,629856⟩ ⟨7463,7776⟩ "HHHHHIDIII" (by decide +kernel)) (
    block ⟨4975,5184⟩ ⟨7463,7776⟩ ⟨4975,5184⟩ "I" (by decide +kernel))))))
private theorem c1728_1519 : Covers 1519 1728 := three 1519 1728 c5184_1519 c5184_3247 c5184_4975
private theorem c864_655 : Covers 655 864 := two 655 864 c1728_655 c1728_1519
theorem c432_223 : Covers 223 432 := two 223 432 c864_223 c864_655
-- row 110319 497664 DDDDIDDDIDIICOHOHOOOHCOHOHHHHHHIDIIII
private theorem c497664_110319 : Covers 110319 497664 := certified 110319 497664 55160 248832 (by decide) (
    CollatzOneOddWords.append (block ⟨110319,497664⟩ ⟨55160,248832⟩ ⟨6275978,28311552⟩ "DDDDIDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨110319,497664⟩ ⟨6275978,28311552⟩ ⟨15886070,71663616⟩ "IICOHOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨110319,497664⟩ ⟨15886070,71663616⟩ ⟨837742,3779136⟩ "HCOHOHHHHH" (by decide +kernel)) (
    block ⟨110319,497664⟩ ⟨837742,3779136⟩ ⟨110319,497664⟩ "HIDIIII" (by decide +kernel)))))
-- row 276207 497664 DDDDDDDIIDIDIIDIICOHOHHHHHHOHCOHHII
private theorem c497664_276207 : Covers 276207 497664 := certified 276207 497664 233050 419904 (by decide) (
    CollatzOneOddWords.append (block ⟨276207,497664⟩ ⟨233050,419904⟩ ⟨26515910,47775744⟩ "DDDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨276207,497664⟩ ⟨26515910,47775744⟩ ⟨31426261,56623104⟩ "IDIIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨276207,497664⟩ ⟨31426261,56623104⟩ ⟨1657245,2985984⟩ "OHHHHHHOHC" (by decide +kernel)) (
    block ⟨276207,497664⟩ ⟨1657245,2985984⟩ ⟨276207,497664⟩ "OHHII" (by decide +kernel)))))
-- row 442095 4478976 DDIICOHCOHHHCOHOHHI
private theorem c4478976_442095 : Covers 442095 4478976 := certified 442095 4478976 349310 3538944 (by decide) (
    CollatzOneOddWords.append (block ⟨442095,4478976⟩ ⟨349310,3538944⟩ ⟨3143788,31850496⟩ "DDIICOHCOH" (by decide +kernel)) (
    block ⟨442095,4478976⟩ ⟨3143788,31850496⟩ ⟨442095,4478976⟩ "HHCOHOHHI" (by decide +kernel)))
-- row 1935087 8957952 DDDDIDIDDDIIIDIIDDIDIICOHOHOOHOHCOHOOOHOHHOOHHOHHICOHHIDDIDIDDIIIIIIIDDDIIIDIDDDIICOHOOOHOHOOHHICOHHOHHIDIICOHOHHHHIIII
private theorem c8957952_1935087 : Covers 1935087 8957952 := certified 1935087 8957952 1224548 5668704 (by decide) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨1224548,5668704⟩ ⟨139326344,644972544⟩ "DDDDIDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨139326344,644972544⟩ ⟨195706682,905969664⟩ "IIIDIIDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨195706682,905969664⟩ ⟨165127513,764411904⟩ "IICOHOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨165127513,764411904⟩ ⟨705339596,3265173504⟩ "OHCOHOOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨705339596,3265173504⟩ ⟨24797095,114791256⟩ "HHOOHHOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨24797095,114791256⟩ ⟨66125585,306110016⟩ "COHHIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨66125585,306110016⟩ ⟨30961406,143327232⟩ "DDIIIIIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨30961406,143327232⟩ ⟨391413320,1811939328⟩ "DDIIIDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨391413320,1811939328⟩ ⟨990764966,4586471424⟩ "IICOHOOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨990764966,4586471424⟩ ⟨208989485,967458816⟩ "HOOHHICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1935087,8957952⟩ ⟨208989485,967458816⟩ ⟨104494741,483729408⟩ "OHHIDIICOH" (by decide +kernel)) (
    block ⟨1935087,8957952⟩ ⟨104494741,483729408⟩ ⟨1935087,8957952⟩ "OHHHHIIII" (by decide +kernel)))))))))))))
-- row 6414063 8957952 DDIDIDIDDIDDDDIDIICOHOHOOOOHHOOOOHOHHOHHHHHHIDDIIIIDIIII
private theorem c8957952_6414063 : Covers 6414063 8957952 := certified 6414063 8957952 5411867 7558272 (by decide) (
    CollatzOneOddWords.append (block ⟨6414063,8957952⟩ ⟨5411867,7558272⟩ ⟨68416685,95551488⟩ "DDIDIDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6414063,8957952⟩ ⟨68416685,95551488⟩ ⟨2919111890,4076863488⟩ "DDDDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6414063,8957952⟩ ⟨2919111890,4076863488⟩ ⟨2078156807,2902376448⟩ "HOHOOOOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6414063,8957952⟩ ⟨2078156807,2902376448⟩ ⟨493156352,688747536⟩ "OOOHOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6414063,8957952⟩ ⟨493156352,688747536⟩ ⟨24353399,34012224⟩ "HHHHIDDIII" (by decide +kernel)) (
    block ⟨6414063,8957952⟩ ⟨24353399,34012224⟩ ⟨6414063,8957952⟩ "IDIIII" (by decide +kernel)))))))
private theorem c4478976_1935087 : Covers 1935087 4478976 := two 1935087 4478976 c8957952_1935087 c8957952_6414063
-- row 3428079 4478976 ODDDDIDDDIIDIDIIIICOHHOHHHHOHCOHOHHI
private theorem c4478976_3428079 : Covers 3428079 4478976 := certified 3428079 4478976 2571059 3359232 (by decide) (
    CollatzOneOddWords.append (block ⟨3428079,4478976⟩ ⟨2571059,3359232⟩ ⟨219397061,286654464⟩ "ODDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3428079,4478976⟩ ⟨219397061,286654464⟩ ⟨346701524,452984832⟩ "IDIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3428079,4478976⟩ ⟨346701524,452984832⟩ ⟨18283089,23887872⟩ "HHOHHHHOHC" (by decide +kernel)) (
    block ⟨3428079,4478976⟩ ⟨18283089,23887872⟩ ⟨3428079,4478976⟩ "OHOHHI" (by decide +kernel)))))
private theorem c1492992_442095 : Covers 442095 1492992 := three 442095 1492992 c4478976_442095 c4478976_1935087 c4478976_3428079
-- row 939759 1492992 DDDIDIICOHOHCOHHOHHICOHHII
private theorem c1492992_939759 : Covers 939759 1492992 := certified 939759 1492992 835342 1327104 (by decide) (
    CollatzOneOddWords.append (block ⟨939759,1492992⟩ ⟨835342,1327104⟩ ⟨8910313,14155776⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨939759,1492992⟩ ⟨8910313,14155776⟩ ⟨1879519,2985984⟩ "OHCOHHOHHI" (by decide +kernel)) (
    block ⟨939759,1492992⟩ ⟨1879519,2985984⟩ ⟨939759,1492992⟩ "COHHII" (by decide +kernel))))
-- row 1437423 1492992 ODDDDIDDDIIDIDIIICOHHHHHHOHCOHOHHI
private theorem c1492992_1437423 : Covers 1437423 1492992 := certified 1437423 1492992 1078067 1119744 (by decide) (
    CollatzOneOddWords.append (block ⟨1437423,1492992⟩ ⟨1078067,1119744⟩ ⟨91995077,95551488⟩ "ODDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1437423,1492992⟩ ⟨91995077,95551488⟩ ⟨109031200,113246208⟩ "IDIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1437423,1492992⟩ ⟨109031200,113246208⟩ ⟨5749693,5971968⟩ "HHHHHOHCOH" (by decide +kernel)) (
    block ⟨1437423,1492992⟩ ⟨5749693,5971968⟩ ⟨1437423,1492992⟩ "OHHI" (by decide +kernel)))))
private theorem c497664_442095 : Covers 442095 497664 := three 442095 497664 c1492992_442095 c1492992_939759 c1492992_1437423
theorem c165888_110319 : Covers 110319 165888 := three 110319 165888 c497664_110319 c497664_276207 c497664_442095
-- row 111 13824 DDDDIDIDIDIICOHOHOHOHCOHHOHHIDIIDIIII
private theorem c13824_111 : Covers 111 13824 := certified 111 13824 71 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨111,13824⟩ ⟨71,8748⟩ ⟨2690,331776⟩ "DDDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨111,13824⟩ ⟨2690,331776⟩ ⟨2270,279936⟩ "IICOHOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨111,13824⟩ ⟨2270,279936⟩ ⟨638,78732⟩ "HCOHHOHHID" (by decide +kernel)) (
    block ⟨111,13824⟩ ⟨638,78732⟩ ⟨111,13824⟩ "IIDIIII" (by decide +kernel)))))
-- row 7023 13824 ODDIIDIIII
private theorem c13824_7023 : Covers 7023 13824 := certified 7023 13824 6667 13122 (by decide) (
    block ⟨7023,13824⟩ ⟨6667,13122⟩ ⟨7023,13824⟩ "ODDIIDIIII" (by decide +kernel))
private theorem c6912_111 : Covers 111 6912 := two 111 6912 c13824_111 c13824_7023
-- row 3567 27648 DDDDDDIDIIDIICOHOHHHHIIII
private theorem c27648_3567 : Covers 3567 27648 := certified 3567 27648 2540 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨3567,27648⟩ ⟨2540,19683⟩ ⟨96331,746496⟩ "DDDDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3567,27648⟩ ⟨96331,746496⟩ ⟨36124,279936⟩ "DIICOHOHHH" (by decide +kernel)) (
    block ⟨3567,27648⟩ ⟨36124,279936⟩ ⟨3567,27648⟩ "HIIII" (by decide +kernel))))
-- row 17391 55296 ODDDDIIDDDIIDDIDIDIIICOHHHHHHHCOHHII
private theorem c55296_17391 : Covers 17391 55296 := certified 17391 55296 12381 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨17391,55296⟩ ⟨12381,39366⟩ ⟨1056536,3359232⟩ "ODDDDIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17391,55296⟩ ⟨1056536,3359232⟩ ⟨1484075,4718592⟩ "IIDDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17391,55296⟩ ⟨1484075,4718592⟩ ⟨34783,110592⟩ "ICOHHHHHHH" (by decide +kernel)) (
    block ⟨17391,55296⟩ ⟨34783,110592⟩ ⟨17391,55296⟩ "COHHII" (by decide +kernel)))))
-- row 45039 110592 DDDIDIICOHOHCOHHHHIDDDIIIDIIII
private theorem c110592_45039 : Covers 45039 110592 := certified 45039 110592 32065 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨45039,110592⟩ ⟨32065,78732⟩ ⟨342025,839808⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨45039,110592⟩ ⟨342025,839808⟩ ⟨96194,236196⟩ "OHCOHHHHID" (by decide +kernel)) (
    block ⟨45039,110592⟩ ⟨96194,236196⟩ ⟨45039,110592⟩ "DDIIIDIIII" (by decide +kernel))))
-- row 100335 110592 DDDDIIIDIIII
private theorem c110592_100335 : Covers 100335 110592 := certified 100335 110592 53573 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨100335,110592⟩ ⟨53573,59049⟩ ⟨225755,248832⟩ "DDDDIIIDII" (by decide +kernel)) (
    block ⟨100335,110592⟩ ⟨225755,248832⟩ ⟨100335,110592⟩ "II" (by decide +kernel)))
private theorem c55296_45039 : Covers 45039 55296 := two 45039 55296 c110592_45039 c110592_100335
private theorem c27648_17391 : Covers 17391 27648 := two 17391 27648 c55296_17391 c55296_45039
private theorem c13824_3567 : Covers 3567 13824 := two 3567 13824 c27648_3567 c27648_17391
-- row 10479 13824 ODDDDIDDDIDDIIDIIICOHHHHOOHHOHODDIIDDIDIDIIICOHHHHHHHCOHHII
private theorem c13824_10479 : Covers 10479 13824 := certified 10479 13824 9947 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨10479,13824⟩ ⟨9947,13122⟩ ⟨848837,1119744⟩ "ODDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10479,13824⟩ ⟨848837,1119744⟩ ⟨4024112,5308416⟩ "DDIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10479,13824⟩ ⟨4024112,5308416⟩ ⟨106105,139968⟩ "HHHHOOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10479,13824⟩ ⟨106105,139968⟩ ⟨1006033,1327104⟩ "ODDIIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10479,13824⟩ ⟨1006033,1327104⟩ ⟨167672,221184⟩ "DIIICOHHHH" (by decide +kernel)) (
    block ⟨10479,13824⟩ ⟨167672,221184⟩ ⟨10479,13824⟩ "HHHCOHHII" (by decide +kernel)))))))
private theorem c6912_3567 : Covers 3567 6912 := two 3567 6912 c13824_3567 c13824_10479
private theorem c3456_111 : Covers 111 3456 := two 111 3456 c6912_111 c6912_3567
-- row 1839 6912 DIDDDIDIDIDIICOHOHOHOHCOHHHHIDIDIIII
private theorem c6912_1839 : Covers 1839 6912 := certified 1839 6912 1747 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨1839,6912⟩ ⟨1747,6561⟩ ⟨22081,82944⟩ "DIDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1839,6912⟩ ⟨22081,82944⟩ ⟨24841,93312⟩ "DIICOHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1839,6912⟩ ⟨24841,93312⟩ ⟨6986,26244⟩ "OHCOHHHHID" (by decide +kernel)) (
    block ⟨1839,6912⟩ ⟨6986,26244⟩ ⟨1839,6912⟩ "IDIIII" (by decide +kernel)))))
-- row 5295 6912 DDIDIIII
private theorem c6912_5295 : Covers 5295 6912 := certified 5295 6912 5027 6561 (by decide) (
    block ⟨5295,6912⟩ ⟨5027,6561⟩ ⟨5295,6912⟩ "DDIDIIII" (by decide +kernel))
private theorem c3456_1839 : Covers 1839 3456 := two 1839 3456 c6912_1839 c6912_5295
private theorem c1728_111 : Covers 111 1728 := two 111 1728 c3456_111 c3456_1839
-- row 975 1728 ODDIIII
private theorem c1728_975 : Covers 975 1728 := certified 975 1728 823 1458 (by decide) (
    block ⟨975,1728⟩ ⟨823,1458⟩ ⟨975,1728⟩ "ODDIIII" (by decide +kernel))
theorem c864_111 : Covers 111 864 := two 111 864 c1728_111 c1728_975
-- row 39 1728 ODDIDDDDDIICOHCOHHOOHHIDIIIDIDIIIICOHHOHHHHI
private theorem c1728_39 : Covers 39 1728 := certified 39 1728 33 1458 (by decide) (
    CollatzOneOddWords.append (block ⟨39,1728⟩ ⟨33,1458⟩ ⟨2837,124416⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨39,1728⟩ ⟨2837,124416⟩ ⟨10772,472392⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨39,1728⟩ ⟨10772,472392⟩ ⟨2834,124416⟩ "HHIDIIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨39,1728⟩ ⟨2834,124416⟩ ⟨472,20736⟩ "IIIICOHHOH" (by decide +kernel)) (
    block ⟨39,1728⟩ ⟨472,20736⟩ ⟨39,1728⟩ "HHHI" (by decide +kernel))))))
-- row 903 3456 DDIDIII
private theorem c3456_903 : Covers 903 3456 := certified 903 3456 572 2187 (by decide) (
    block ⟨903,3456⟩ ⟨572,2187⟩ ⟨903,3456⟩ "DDIDIII" (by decide +kernel))
-- row 2631 3456 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c3456_2631 : Covers 2631 3456 := certified 2631 3456 2221 2916 (by decide) (
    CollatzOneOddWords.append (block ⟨2631,3456⟩ ⟨2221,2916⟩ ⟨126345,165888⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2631,3456⟩ ⟨126345,165888⟩ ⟨53301,69984⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2631,3456⟩ ⟨53301,69984⟩ ⟨5921,7776⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨2631,3456⟩ ⟨5921,7776⟩ ⟨2631,3456⟩ "II" (by decide +kernel)))))
private theorem c1728_903 : Covers 903 1728 := two 903 1728 c3456_903 c3456_2631
private theorem c864_39 : Covers 39 864 := two 39 864 c1728_39 c1728_903
-- row 471 864 DDIII
private theorem c864_471 : Covers 471 864 := certified 471 864 398 729 (by decide) (
    block ⟨471,864⟩ ⟨398,729⟩ ⟨471,864⟩ "DDIII" (by decide +kernel))
theorem c432_39 : Covers 39 432 := two 39 432 c864_39 c864_471
-- row 23 432 O
private theorem c432_23 : Covers 23 432 := certified 23 432 15 288 (by decide) (
    block ⟨23,432⟩ ⟨15,288⟩ ⟨23,432⟩ "O" (by decide +kernel))
-- row 167 432 O
private theorem c432_167 : Covers 167 432 := certified 167 432 111 288 (by decide) (
    block ⟨167,432⟩ ⟨111,288⟩ ⟨167,432⟩ "O" (by decide +kernel))
-- row 311 432 O
private theorem c432_311 : Covers 311 432 := certified 311 432 207 288 (by decide) (
    block ⟨311,432⟩ ⟨207,288⟩ ⟨311,432⟩ "O" (by decide +kernel))
private theorem c144_23 : Covers 23 144 := three 23 144 c432_23 c432_167 c432_311
-- row 71 432 O
private theorem c432_71 : Covers 71 432 := certified 71 432 47 288 (by decide) (
    block ⟨71,432⟩ ⟨47,288⟩ ⟨71,432⟩ "O" (by decide +kernel))
-- row 215 432 O
private theorem c432_215 : Covers 215 432 := certified 215 432 143 288 (by decide) (
    block ⟨215,432⟩ ⟨143,288⟩ ⟨215,432⟩ "O" (by decide +kernel))
-- row 359 432 O
private theorem c432_359 : Covers 359 432 := certified 359 432 239 288 (by decide) (
    block ⟨359,432⟩ ⟨239,288⟩ ⟨359,432⟩ "O" (by decide +kernel))
private theorem c144_71 : Covers 71 144 := three 71 144 c432_71 c432_215 c432_359
-- row 119 432 O
private theorem c432_119 : Covers 119 432 := certified 119 432 79 288 (by decide) (
    block ⟨119,432⟩ ⟨79,288⟩ ⟨119,432⟩ "O" (by decide +kernel))
-- row 263 432 O
private theorem c432_263 : Covers 263 432 := certified 263 432 175 288 (by decide) (
    block ⟨263,432⟩ ⟨175,288⟩ ⟨263,432⟩ "O" (by decide +kernel))
-- row 407 432 O
private theorem c432_407 : Covers 407 432 := certified 407 432 271 288 (by decide) (
    block ⟨407,432⟩ ⟨271,288⟩ ⟨407,432⟩ "O" (by decide +kernel))
private theorem c144_119 : Covers 119 144 := three 119 144 c432_119 c432_263 c432_407
theorem c48_23 : Covers 23 48 := three 23 48 c144_23 c144_71 c144_119
-- row 1215 1296 ODDDDDDIDDIDIIICOHHHHHOHOHODDIDDIDIIICOHHHHHOHOHHI
theorem c1296_1215 : Covers 1215 1296 := certified 1215 1296 911 972 (by decide) (
    CollatzOneOddWords.append (block ⟨1215,1296⟩ ⟨911,972⟩ ⟨233300,248832⟩ "ODDDDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1215,1296⟩ ⟨233300,248832⟩ ⟨51844,55296⟩ "IDIIICOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1215,1296⟩ ⟨51844,55296⟩ ⟨29165,31104⟩ "HHOHOHODDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1215,1296⟩ ⟨29165,31104⟩ ⟨103696,110592⟩ "DDIDIIICOH" (by decide +kernel)) (
    block ⟨1215,1296⟩ ⟨103696,110592⟩ ⟨1215,1296⟩ "HHHHOHOHHI" (by decide +kernel))))))
-- row 1119 3456 OOOHODDIIIII
theorem c3456_1119 : Covers 1119 3456 := certified 1119 3456 839 2592 (by decide) (
    CollatzOneOddWords.append (block ⟨1119,3456⟩ ⟨839,2592⟩ ⟨2519,7776⟩ "OOOHODDIII" (by decide +kernel)) (
    block ⟨1119,3456⟩ ⟨2519,7776⟩ ⟨1119,3456⟩ "II" (by decide +kernel)))
-- row 1611 2592 DIDII
theorem c2592_1611 : Covers 1611 2592 := certified 1611 2592 1360 2187 (by decide) (
    block ⟨1611,2592⟩ ⟨1360,2187⟩ ⟨1611,2592⟩ "DIDII" (by decide +kernel))
end CollatzOneOddTable
