import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 4 432 D
private theorem c432_4 : Covers 4 432 := certified 4 432 2 216 (by decide) (
    block ⟨4,432⟩ ⟨2,216⟩ ⟨4,432⟩ "D" (by decide +kernel))
-- row 148 432 D
private theorem c432_148 : Covers 148 432 := certified 148 432 74 216 (by decide) (
    block ⟨148,432⟩ ⟨74,216⟩ ⟨148,432⟩ "D" (by decide +kernel))
-- row 292 432 D
private theorem c432_292 : Covers 292 432 := certified 292 432 146 216 (by decide) (
    block ⟨292,432⟩ ⟨146,216⟩ ⟨292,432⟩ "D" (by decide +kernel))
private theorem c144_4 : Covers 4 144 := three 4 144 c432_4 c432_148 c432_292
-- row 52 432 D
private theorem c432_52 : Covers 52 432 := certified 52 432 26 216 (by decide) (
    block ⟨52,432⟩ ⟨26,216⟩ ⟨52,432⟩ "D" (by decide +kernel))
-- row 196 432 D
private theorem c432_196 : Covers 196 432 := certified 196 432 98 216 (by decide) (
    block ⟨196,432⟩ ⟨98,216⟩ ⟨196,432⟩ "D" (by decide +kernel))
-- row 340 432 D
private theorem c432_340 : Covers 340 432 := certified 340 432 170 216 (by decide) (
    block ⟨340,432⟩ ⟨170,216⟩ ⟨340,432⟩ "D" (by decide +kernel))
private theorem c144_52 : Covers 52 144 := three 52 144 c432_52 c432_196 c432_340
-- row 100 432 D
private theorem c432_100 : Covers 100 432 := certified 100 432 50 216 (by decide) (
    block ⟨100,432⟩ ⟨50,216⟩ ⟨100,432⟩ "D" (by decide +kernel))
-- row 244 432 D
private theorem c432_244 : Covers 244 432 := certified 244 432 122 216 (by decide) (
    block ⟨244,432⟩ ⟨122,216⟩ ⟨244,432⟩ "D" (by decide +kernel))
-- row 388 432 D
private theorem c432_388 : Covers 388 432 := certified 388 432 194 216 (by decide) (
    block ⟨388,432⟩ ⟨194,216⟩ ⟨388,432⟩ "D" (by decide +kernel))
private theorem c144_100 : Covers 100 144 := three 100 144 c432_100 c432_244 c432_388
private theorem c48_4 : Covers 4 48 := three 4 48 c144_4 c144_52 c144_100
-- row 20 432 D
private theorem c432_20 : Covers 20 432 := certified 20 432 10 216 (by decide) (
    block ⟨20,432⟩ ⟨10,216⟩ ⟨20,432⟩ "D" (by decide +kernel))
-- row 164 432 D
private theorem c432_164 : Covers 164 432 := certified 164 432 82 216 (by decide) (
    block ⟨164,432⟩ ⟨82,216⟩ ⟨164,432⟩ "D" (by decide +kernel))
-- row 308 432 D
private theorem c432_308 : Covers 308 432 := certified 308 432 154 216 (by decide) (
    block ⟨308,432⟩ ⟨154,216⟩ ⟨308,432⟩ "D" (by decide +kernel))
private theorem c144_20 : Covers 20 144 := three 20 144 c432_20 c432_164 c432_308
-- row 68 432 D
private theorem c432_68 : Covers 68 432 := certified 68 432 34 216 (by decide) (
    block ⟨68,432⟩ ⟨34,216⟩ ⟨68,432⟩ "D" (by decide +kernel))
-- row 212 432 D
private theorem c432_212 : Covers 212 432 := certified 212 432 106 216 (by decide) (
    block ⟨212,432⟩ ⟨106,216⟩ ⟨212,432⟩ "D" (by decide +kernel))
-- row 356 432 D
private theorem c432_356 : Covers 356 432 := certified 356 432 178 216 (by decide) (
    block ⟨356,432⟩ ⟨178,216⟩ ⟨356,432⟩ "D" (by decide +kernel))
private theorem c144_68 : Covers 68 144 := three 68 144 c432_68 c432_212 c432_356
-- row 116 432 D
private theorem c432_116 : Covers 116 432 := certified 116 432 58 216 (by decide) (
    block ⟨116,432⟩ ⟨58,216⟩ ⟨116,432⟩ "D" (by decide +kernel))
-- row 260 432 D
private theorem c432_260 : Covers 260 432 := certified 260 432 130 216 (by decide) (
    block ⟨260,432⟩ ⟨130,216⟩ ⟨260,432⟩ "D" (by decide +kernel))
-- row 404 432 D
private theorem c432_404 : Covers 404 432 := certified 404 432 202 216 (by decide) (
    block ⟨404,432⟩ ⟨202,216⟩ ⟨404,432⟩ "D" (by decide +kernel))
private theorem c144_116 : Covers 116 144 := three 116 144 c432_116 c432_260 c432_404
private theorem c48_20 : Covers 20 48 := three 20 48 c144_20 c144_68 c144_116
-- row 36 432 D
private theorem c432_36 : Covers 36 432 := certified 36 432 18 216 (by decide) (
    block ⟨36,432⟩ ⟨18,216⟩ ⟨36,432⟩ "D" (by decide +kernel))
-- row 180 432 D
private theorem c432_180 : Covers 180 432 := certified 180 432 90 216 (by decide) (
    block ⟨180,432⟩ ⟨90,216⟩ ⟨180,432⟩ "D" (by decide +kernel))
-- row 324 432 D
private theorem c432_324 : Covers 324 432 := certified 324 432 162 216 (by decide) (
    block ⟨324,432⟩ ⟨162,216⟩ ⟨324,432⟩ "D" (by decide +kernel))
private theorem c144_36 : Covers 36 144 := three 36 144 c432_36 c432_180 c432_324
-- row 84 432 D
private theorem c432_84 : Covers 84 432 := certified 84 432 42 216 (by decide) (
    block ⟨84,432⟩ ⟨42,216⟩ ⟨84,432⟩ "D" (by decide +kernel))
-- row 228 432 D
private theorem c432_228 : Covers 228 432 := certified 228 432 114 216 (by decide) (
    block ⟨228,432⟩ ⟨114,216⟩ ⟨228,432⟩ "D" (by decide +kernel))
-- row 372 432 D
private theorem c432_372 : Covers 372 432 := certified 372 432 186 216 (by decide) (
    block ⟨372,432⟩ ⟨186,216⟩ ⟨372,432⟩ "D" (by decide +kernel))
private theorem c144_84 : Covers 84 144 := three 84 144 c432_84 c432_228 c432_372
-- row 132 432 D
private theorem c432_132 : Covers 132 432 := certified 132 432 66 216 (by decide) (
    block ⟨132,432⟩ ⟨66,216⟩ ⟨132,432⟩ "D" (by decide +kernel))
-- row 276 432 D
private theorem c432_276 : Covers 276 432 := certified 276 432 138 216 (by decide) (
    block ⟨276,432⟩ ⟨138,216⟩ ⟨276,432⟩ "D" (by decide +kernel))
-- row 420 432 D
private theorem c432_420 : Covers 420 432 := certified 420 432 210 216 (by decide) (
    block ⟨420,432⟩ ⟨210,216⟩ ⟨420,432⟩ "D" (by decide +kernel))
private theorem c144_132 : Covers 132 144 := three 132 144 c432_132 c432_276 c432_420
private theorem c48_36 : Covers 36 48 := three 36 48 c144_36 c144_84 c144_132
private theorem c16_4 : Covers 4 16 := three 4 16 c48_4 c48_20 c48_36
-- row 12 432 D
private theorem c432_12 : Covers 12 432 := certified 12 432 6 216 (by decide) (
    block ⟨12,432⟩ ⟨6,216⟩ ⟨12,432⟩ "D" (by decide +kernel))
-- row 156 432 D
private theorem c432_156 : Covers 156 432 := certified 156 432 78 216 (by decide) (
    block ⟨156,432⟩ ⟨78,216⟩ ⟨156,432⟩ "D" (by decide +kernel))
-- row 300 432 D
private theorem c432_300 : Covers 300 432 := certified 300 432 150 216 (by decide) (
    block ⟨300,432⟩ ⟨150,216⟩ ⟨300,432⟩ "D" (by decide +kernel))
private theorem c144_12 : Covers 12 144 := three 12 144 c432_12 c432_156 c432_300
-- row 60 432 D
private theorem c432_60 : Covers 60 432 := certified 60 432 30 216 (by decide) (
    block ⟨60,432⟩ ⟨30,216⟩ ⟨60,432⟩ "D" (by decide +kernel))
-- row 204 432 D
private theorem c432_204 : Covers 204 432 := certified 204 432 102 216 (by decide) (
    block ⟨204,432⟩ ⟨102,216⟩ ⟨204,432⟩ "D" (by decide +kernel))
-- row 348 432 D
private theorem c432_348 : Covers 348 432 := certified 348 432 174 216 (by decide) (
    block ⟨348,432⟩ ⟨174,216⟩ ⟨348,432⟩ "D" (by decide +kernel))
private theorem c144_60 : Covers 60 144 := three 60 144 c432_60 c432_204 c432_348
-- row 108 432 D
private theorem c432_108 : Covers 108 432 := certified 108 432 54 216 (by decide) (
    block ⟨108,432⟩ ⟨54,216⟩ ⟨108,432⟩ "D" (by decide +kernel))
-- row 252 432 D
private theorem c432_252 : Covers 252 432 := certified 252 432 126 216 (by decide) (
    block ⟨252,432⟩ ⟨126,216⟩ ⟨252,432⟩ "D" (by decide +kernel))
-- row 396 432 D
private theorem c432_396 : Covers 396 432 := certified 396 432 198 216 (by decide) (
    block ⟨396,432⟩ ⟨198,216⟩ ⟨396,432⟩ "D" (by decide +kernel))
private theorem c144_108 : Covers 108 144 := three 108 144 c432_108 c432_252 c432_396
private theorem c48_12 : Covers 12 48 := three 12 48 c144_12 c144_60 c144_108
-- row 28 432 D
private theorem c432_28 : Covers 28 432 := certified 28 432 14 216 (by decide) (
    block ⟨28,432⟩ ⟨14,216⟩ ⟨28,432⟩ "D" (by decide +kernel))
-- row 172 432 D
private theorem c432_172 : Covers 172 432 := certified 172 432 86 216 (by decide) (
    block ⟨172,432⟩ ⟨86,216⟩ ⟨172,432⟩ "D" (by decide +kernel))
-- row 316 432 D
private theorem c432_316 : Covers 316 432 := certified 316 432 158 216 (by decide) (
    block ⟨316,432⟩ ⟨158,216⟩ ⟨316,432⟩ "D" (by decide +kernel))
private theorem c144_28 : Covers 28 144 := three 28 144 c432_28 c432_172 c432_316
-- row 76 432 D
private theorem c432_76 : Covers 76 432 := certified 76 432 38 216 (by decide) (
    block ⟨76,432⟩ ⟨38,216⟩ ⟨76,432⟩ "D" (by decide +kernel))
-- row 220 432 D
private theorem c432_220 : Covers 220 432 := certified 220 432 110 216 (by decide) (
    block ⟨220,432⟩ ⟨110,216⟩ ⟨220,432⟩ "D" (by decide +kernel))
-- row 364 432 D
private theorem c432_364 : Covers 364 432 := certified 364 432 182 216 (by decide) (
    block ⟨364,432⟩ ⟨182,216⟩ ⟨364,432⟩ "D" (by decide +kernel))
private theorem c144_76 : Covers 76 144 := three 76 144 c432_76 c432_220 c432_364
-- row 124 432 D
private theorem c432_124 : Covers 124 432 := certified 124 432 62 216 (by decide) (
    block ⟨124,432⟩ ⟨62,216⟩ ⟨124,432⟩ "D" (by decide +kernel))
-- row 268 432 D
private theorem c432_268 : Covers 268 432 := certified 268 432 134 216 (by decide) (
    block ⟨268,432⟩ ⟨134,216⟩ ⟨268,432⟩ "D" (by decide +kernel))
-- row 412 432 D
private theorem c432_412 : Covers 412 432 := certified 412 432 206 216 (by decide) (
    block ⟨412,432⟩ ⟨206,216⟩ ⟨412,432⟩ "D" (by decide +kernel))
private theorem c144_124 : Covers 124 144 := three 124 144 c432_124 c432_268 c432_412
private theorem c48_28 : Covers 28 48 := three 28 48 c144_28 c144_76 c144_124
-- row 44 432 D
private theorem c432_44 : Covers 44 432 := certified 44 432 22 216 (by decide) (
    block ⟨44,432⟩ ⟨22,216⟩ ⟨44,432⟩ "D" (by decide +kernel))
-- row 188 432 D
private theorem c432_188 : Covers 188 432 := certified 188 432 94 216 (by decide) (
    block ⟨188,432⟩ ⟨94,216⟩ ⟨188,432⟩ "D" (by decide +kernel))
-- row 332 432 D
private theorem c432_332 : Covers 332 432 := certified 332 432 166 216 (by decide) (
    block ⟨332,432⟩ ⟨166,216⟩ ⟨332,432⟩ "D" (by decide +kernel))
private theorem c144_44 : Covers 44 144 := three 44 144 c432_44 c432_188 c432_332
-- row 92 432 D
private theorem c432_92 : Covers 92 432 := certified 92 432 46 216 (by decide) (
    block ⟨92,432⟩ ⟨46,216⟩ ⟨92,432⟩ "D" (by decide +kernel))
-- row 236 432 D
private theorem c432_236 : Covers 236 432 := certified 236 432 118 216 (by decide) (
    block ⟨236,432⟩ ⟨118,216⟩ ⟨236,432⟩ "D" (by decide +kernel))
-- row 380 432 D
private theorem c432_380 : Covers 380 432 := certified 380 432 190 216 (by decide) (
    block ⟨380,432⟩ ⟨190,216⟩ ⟨380,432⟩ "D" (by decide +kernel))
private theorem c144_92 : Covers 92 144 := three 92 144 c432_92 c432_236 c432_380
-- row 140 432 D
private theorem c432_140 : Covers 140 432 := certified 140 432 70 216 (by decide) (
    block ⟨140,432⟩ ⟨70,216⟩ ⟨140,432⟩ "D" (by decide +kernel))
-- row 284 432 D
private theorem c432_284 : Covers 284 432 := certified 284 432 142 216 (by decide) (
    block ⟨284,432⟩ ⟨142,216⟩ ⟨284,432⟩ "D" (by decide +kernel))
-- row 428 432 D
private theorem c432_428 : Covers 428 432 := certified 428 432 214 216 (by decide) (
    block ⟨428,432⟩ ⟨214,216⟩ ⟨428,432⟩ "D" (by decide +kernel))
private theorem c144_140 : Covers 140 144 := three 140 144 c432_140 c432_284 c432_428
private theorem c48_44 : Covers 44 48 := three 44 48 c144_44 c144_92 c144_140
private theorem c16_12 : Covers 12 16 := three 12 16 c48_12 c48_28 c48_44
private theorem c8_4 : Covers 4 8 := two 4 8 c16_4 c16_12
-- row 8 432 D
private theorem c432_8 : Covers 8 432 := certified 8 432 4 216 (by decide) (
    block ⟨8,432⟩ ⟨4,216⟩ ⟨8,432⟩ "D" (by decide +kernel))
-- row 152 432 D
private theorem c432_152 : Covers 152 432 := certified 152 432 76 216 (by decide) (
    block ⟨152,432⟩ ⟨76,216⟩ ⟨152,432⟩ "D" (by decide +kernel))
-- row 296 432 D
private theorem c432_296 : Covers 296 432 := certified 296 432 148 216 (by decide) (
    block ⟨296,432⟩ ⟨148,216⟩ ⟨296,432⟩ "D" (by decide +kernel))
private theorem c144_8 : Covers 8 144 := three 8 144 c432_8 c432_152 c432_296
-- row 56 432 D
private theorem c432_56 : Covers 56 432 := certified 56 432 28 216 (by decide) (
    block ⟨56,432⟩ ⟨28,216⟩ ⟨56,432⟩ "D" (by decide +kernel))
-- row 200 432 D
private theorem c432_200 : Covers 200 432 := certified 200 432 100 216 (by decide) (
    block ⟨200,432⟩ ⟨100,216⟩ ⟨200,432⟩ "D" (by decide +kernel))
-- row 344 432 D
private theorem c432_344 : Covers 344 432 := certified 344 432 172 216 (by decide) (
    block ⟨344,432⟩ ⟨172,216⟩ ⟨344,432⟩ "D" (by decide +kernel))
private theorem c144_56 : Covers 56 144 := three 56 144 c432_56 c432_200 c432_344
-- row 104 432 D
private theorem c432_104 : Covers 104 432 := certified 104 432 52 216 (by decide) (
    block ⟨104,432⟩ ⟨52,216⟩ ⟨104,432⟩ "D" (by decide +kernel))
-- row 248 432 D
private theorem c432_248 : Covers 248 432 := certified 248 432 124 216 (by decide) (
    block ⟨248,432⟩ ⟨124,216⟩ ⟨248,432⟩ "D" (by decide +kernel))
-- row 392 432 D
private theorem c432_392 : Covers 392 432 := certified 392 432 196 216 (by decide) (
    block ⟨392,432⟩ ⟨196,216⟩ ⟨392,432⟩ "D" (by decide +kernel))
private theorem c144_104 : Covers 104 144 := three 104 144 c432_104 c432_248 c432_392
private theorem c48_8 : Covers 8 48 := three 8 48 c144_8 c144_56 c144_104
-- row 24 432 D
private theorem c432_24 : Covers 24 432 := certified 24 432 12 216 (by decide) (
    block ⟨24,432⟩ ⟨12,216⟩ ⟨24,432⟩ "D" (by decide +kernel))
-- row 168 432 D
private theorem c432_168 : Covers 168 432 := certified 168 432 84 216 (by decide) (
    block ⟨168,432⟩ ⟨84,216⟩ ⟨168,432⟩ "D" (by decide +kernel))
-- row 312 432 D
private theorem c432_312 : Covers 312 432 := certified 312 432 156 216 (by decide) (
    block ⟨312,432⟩ ⟨156,216⟩ ⟨312,432⟩ "D" (by decide +kernel))
private theorem c144_24 : Covers 24 144 := three 24 144 c432_24 c432_168 c432_312
-- row 72 432 D
private theorem c432_72 : Covers 72 432 := certified 72 432 36 216 (by decide) (
    block ⟨72,432⟩ ⟨36,216⟩ ⟨72,432⟩ "D" (by decide +kernel))
-- row 216 432 D
private theorem c432_216 : Covers 216 432 := certified 216 432 108 216 (by decide) (
    block ⟨216,432⟩ ⟨108,216⟩ ⟨216,432⟩ "D" (by decide +kernel))
-- row 360 432 D
private theorem c432_360 : Covers 360 432 := certified 360 432 180 216 (by decide) (
    block ⟨360,432⟩ ⟨180,216⟩ ⟨360,432⟩ "D" (by decide +kernel))
private theorem c144_72 : Covers 72 144 := three 72 144 c432_72 c432_216 c432_360
-- row 120 432 D
private theorem c432_120 : Covers 120 432 := certified 120 432 60 216 (by decide) (
    block ⟨120,432⟩ ⟨60,216⟩ ⟨120,432⟩ "D" (by decide +kernel))
-- row 264 432 D
private theorem c432_264 : Covers 264 432 := certified 264 432 132 216 (by decide) (
    block ⟨264,432⟩ ⟨132,216⟩ ⟨264,432⟩ "D" (by decide +kernel))
-- row 408 432 D
private theorem c432_408 : Covers 408 432 := certified 408 432 204 216 (by decide) (
    block ⟨408,432⟩ ⟨204,216⟩ ⟨408,432⟩ "D" (by decide +kernel))
private theorem c144_120 : Covers 120 144 := three 120 144 c432_120 c432_264 c432_408
private theorem c48_24 : Covers 24 48 := three 24 48 c144_24 c144_72 c144_120
-- row 40 432 D
private theorem c432_40 : Covers 40 432 := certified 40 432 20 216 (by decide) (
    block ⟨40,432⟩ ⟨20,216⟩ ⟨40,432⟩ "D" (by decide +kernel))
-- row 184 432 D
private theorem c432_184 : Covers 184 432 := certified 184 432 92 216 (by decide) (
    block ⟨184,432⟩ ⟨92,216⟩ ⟨184,432⟩ "D" (by decide +kernel))
-- row 328 432 D
private theorem c432_328 : Covers 328 432 := certified 328 432 164 216 (by decide) (
    block ⟨328,432⟩ ⟨164,216⟩ ⟨328,432⟩ "D" (by decide +kernel))
private theorem c144_40 : Covers 40 144 := three 40 144 c432_40 c432_184 c432_328
-- row 88 432 D
private theorem c432_88 : Covers 88 432 := certified 88 432 44 216 (by decide) (
    block ⟨88,432⟩ ⟨44,216⟩ ⟨88,432⟩ "D" (by decide +kernel))
-- row 232 432 D
private theorem c432_232 : Covers 232 432 := certified 232 432 116 216 (by decide) (
    block ⟨232,432⟩ ⟨116,216⟩ ⟨232,432⟩ "D" (by decide +kernel))
-- row 376 432 D
private theorem c432_376 : Covers 376 432 := certified 376 432 188 216 (by decide) (
    block ⟨376,432⟩ ⟨188,216⟩ ⟨376,432⟩ "D" (by decide +kernel))
private theorem c144_88 : Covers 88 144 := three 88 144 c432_88 c432_232 c432_376
-- row 136 432 D
private theorem c432_136 : Covers 136 432 := certified 136 432 68 216 (by decide) (
    block ⟨136,432⟩ ⟨68,216⟩ ⟨136,432⟩ "D" (by decide +kernel))
-- row 280 432 D
private theorem c432_280 : Covers 280 432 := certified 280 432 140 216 (by decide) (
    block ⟨280,432⟩ ⟨140,216⟩ ⟨280,432⟩ "D" (by decide +kernel))
-- row 424 432 D
private theorem c432_424 : Covers 424 432 := certified 424 432 212 216 (by decide) (
    block ⟨424,432⟩ ⟨212,216⟩ ⟨424,432⟩ "D" (by decide +kernel))
private theorem c144_136 : Covers 136 144 := three 136 144 c432_136 c432_280 c432_424
private theorem c48_40 : Covers 40 48 := three 40 48 c144_40 c144_88 c144_136
private theorem c16_8 : Covers 8 16 := three 8 16 c48_8 c48_24 c48_40
-- row 16 432 D
private theorem c432_16 : Covers 16 432 := certified 16 432 8 216 (by decide) (
    block ⟨16,432⟩ ⟨8,216⟩ ⟨16,432⟩ "D" (by decide +kernel))
-- row 160 432 D
private theorem c432_160 : Covers 160 432 := certified 160 432 80 216 (by decide) (
    block ⟨160,432⟩ ⟨80,216⟩ ⟨160,432⟩ "D" (by decide +kernel))
-- row 304 432 D
private theorem c432_304 : Covers 304 432 := certified 304 432 152 216 (by decide) (
    block ⟨304,432⟩ ⟨152,216⟩ ⟨304,432⟩ "D" (by decide +kernel))
private theorem c144_16 : Covers 16 144 := three 16 144 c432_16 c432_160 c432_304
-- row 64 432 D
private theorem c432_64 : Covers 64 432 := certified 64 432 32 216 (by decide) (
    block ⟨64,432⟩ ⟨32,216⟩ ⟨64,432⟩ "D" (by decide +kernel))
-- row 208 432 D
private theorem c432_208 : Covers 208 432 := certified 208 432 104 216 (by decide) (
    block ⟨208,432⟩ ⟨104,216⟩ ⟨208,432⟩ "D" (by decide +kernel))
-- row 352 432 D
private theorem c432_352 : Covers 352 432 := certified 352 432 176 216 (by decide) (
    block ⟨352,432⟩ ⟨176,216⟩ ⟨352,432⟩ "D" (by decide +kernel))
private theorem c144_64 : Covers 64 144 := three 64 144 c432_64 c432_208 c432_352
-- row 112 432 D
private theorem c432_112 : Covers 112 432 := certified 112 432 56 216 (by decide) (
    block ⟨112,432⟩ ⟨56,216⟩ ⟨112,432⟩ "D" (by decide +kernel))
-- row 256 432 D
private theorem c432_256 : Covers 256 432 := certified 256 432 128 216 (by decide) (
    block ⟨256,432⟩ ⟨128,216⟩ ⟨256,432⟩ "D" (by decide +kernel))
-- row 400 432 D
private theorem c432_400 : Covers 400 432 := certified 400 432 200 216 (by decide) (
    block ⟨400,432⟩ ⟨200,216⟩ ⟨400,432⟩ "D" (by decide +kernel))
private theorem c144_112 : Covers 112 144 := three 112 144 c432_112 c432_256 c432_400
private theorem c48_16 : Covers 16 48 := three 16 48 c144_16 c144_64 c144_112
-- row 32 432 D
private theorem c432_32 : Covers 32 432 := certified 32 432 16 216 (by decide) (
    block ⟨32,432⟩ ⟨16,216⟩ ⟨32,432⟩ "D" (by decide +kernel))
-- row 176 432 D
private theorem c432_176 : Covers 176 432 := certified 176 432 88 216 (by decide) (
    block ⟨176,432⟩ ⟨88,216⟩ ⟨176,432⟩ "D" (by decide +kernel))
-- row 320 432 D
private theorem c432_320 : Covers 320 432 := certified 320 432 160 216 (by decide) (
    block ⟨320,432⟩ ⟨160,216⟩ ⟨320,432⟩ "D" (by decide +kernel))
private theorem c144_32 : Covers 32 144 := three 32 144 c432_32 c432_176 c432_320
-- row 80 432 D
private theorem c432_80 : Covers 80 432 := certified 80 432 40 216 (by decide) (
    block ⟨80,432⟩ ⟨40,216⟩ ⟨80,432⟩ "D" (by decide +kernel))
-- row 224 432 D
private theorem c432_224 : Covers 224 432 := certified 224 432 112 216 (by decide) (
    block ⟨224,432⟩ ⟨112,216⟩ ⟨224,432⟩ "D" (by decide +kernel))
-- row 368 432 D
private theorem c432_368 : Covers 368 432 := certified 368 432 184 216 (by decide) (
    block ⟨368,432⟩ ⟨184,216⟩ ⟨368,432⟩ "D" (by decide +kernel))
private theorem c144_80 : Covers 80 144 := three 80 144 c432_80 c432_224 c432_368
-- row 128 432 D
private theorem c432_128 : Covers 128 432 := certified 128 432 64 216 (by decide) (
    block ⟨128,432⟩ ⟨64,216⟩ ⟨128,432⟩ "D" (by decide +kernel))
-- row 272 432 D
private theorem c432_272 : Covers 272 432 := certified 272 432 136 216 (by decide) (
    block ⟨272,432⟩ ⟨136,216⟩ ⟨272,432⟩ "D" (by decide +kernel))
-- row 416 432 D
private theorem c432_416 : Covers 416 432 := certified 416 432 208 216 (by decide) (
    block ⟨416,432⟩ ⟨208,216⟩ ⟨416,432⟩ "D" (by decide +kernel))
private theorem c144_128 : Covers 128 144 := three 128 144 c432_128 c432_272 c432_416
private theorem c48_32 : Covers 32 48 := three 32 48 c144_32 c144_80 c144_128
-- row 48 432 D
private theorem c432_48 : Covers 48 432 := certified 48 432 24 216 (by decide) (
    block ⟨48,432⟩ ⟨24,216⟩ ⟨48,432⟩ "D" (by decide +kernel))
-- row 192 432 D
private theorem c432_192 : Covers 192 432 := certified 192 432 96 216 (by decide) (
    block ⟨192,432⟩ ⟨96,216⟩ ⟨192,432⟩ "D" (by decide +kernel))
-- row 336 432 D
private theorem c432_336 : Covers 336 432 := certified 336 432 168 216 (by decide) (
    block ⟨336,432⟩ ⟨168,216⟩ ⟨336,432⟩ "D" (by decide +kernel))
private theorem c144_48 : Covers 48 144 := three 48 144 c432_48 c432_192 c432_336
-- row 96 432 D
private theorem c432_96 : Covers 96 432 := certified 96 432 48 216 (by decide) (
    block ⟨96,432⟩ ⟨48,216⟩ ⟨96,432⟩ "D" (by decide +kernel))
-- row 240 432 D
private theorem c432_240 : Covers 240 432 := certified 240 432 120 216 (by decide) (
    block ⟨240,432⟩ ⟨120,216⟩ ⟨240,432⟩ "D" (by decide +kernel))
-- row 384 432 D
private theorem c432_384 : Covers 384 432 := certified 384 432 192 216 (by decide) (
    block ⟨384,432⟩ ⟨192,216⟩ ⟨384,432⟩ "D" (by decide +kernel))
private theorem c144_96 : Covers 96 144 := three 96 144 c432_96 c432_240 c432_384
-- row 144 432 D
private theorem c432_144 : Covers 144 432 := certified 144 432 72 216 (by decide) (
    block ⟨144,432⟩ ⟨72,216⟩ ⟨144,432⟩ "D" (by decide +kernel))
-- row 288 432 D
private theorem c432_288 : Covers 288 432 := certified 288 432 144 216 (by decide) (
    block ⟨288,432⟩ ⟨144,216⟩ ⟨288,432⟩ "D" (by decide +kernel))
-- row 432 432 D
private theorem c432_432 : Covers 432 432 := certified 432 432 216 216 (by decide) (
    block ⟨432,432⟩ ⟨216,216⟩ ⟨432,432⟩ "D" (by decide +kernel))
private theorem c144_144 : Covers 144 144 := three 144 144 c432_144 c432_288 c432_432
private theorem c48_48 : Covers 48 48 := three 48 48 c144_48 c144_96 c144_144
private theorem c16_16 : Covers 16 16 := three 16 16 c48_16 c48_32 c48_48
private theorem c8_8 : Covers 8 8 := two 8 8 c16_8 c16_16
theorem c4_4 : Covers 4 4 := two 4 4 c8_4 c8_8
-- row 2239 419904 ODDDDIDIDDDDIIDIDIIIICOHHOHHHHOHOOOHHOHHI
private theorem c419904_2239 : Covers 2239 419904 := certified 2239 419904 1679 314928 (by decide) (
    CollatzOneOddWords.append (block ⟨2239,419904⟩ ⟨1679,314928⟩ ⟨143300,26873856⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2239,419904⟩ ⟨143300,26873856⟩ ⟨201287,37748736⟩ "DDIIDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2239,419904⟩ ⟨201287,37748736⟩ ⟨14153,2654208⟩ "ICOHHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2239,419904⟩ ⟨14153,2654208⟩ ⟨3359,629856⟩ "OHOOOHHOHH" (by decide +kernel)) (
    block ⟨2239,419904⟩ ⟨3359,629856⟩ ⟨2239,419904⟩ "I" (by decide +kernel))))))
-- row 142207 419904 DDIIIDDDIICOHOOOHHOOHHOHHI
private theorem c419904_142207 : Covers 142207 419904 := certified 142207 419904 126407 373248 (by decide) (
    CollatzOneOddWords.append (block ⟨142207,419904⟩ ⟨126407,373248⟩ ⟨532675,1572864⟩ "DDIIIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨142207,419904⟩ ⟨532675,1572864⟩ ⟨2275316,6718464⟩ "COHOOOHHOO" (by decide +kernel)) (
    block ⟨142207,419904⟩ ⟨2275316,6718464⟩ ⟨142207,419904⟩ "HHOHHI" (by decide +kernel))))
-- row 282175 419904 ODDDDIDIDDDDIICOHOOOOHHHHHHOHHICODDDDIIDDDDIIIIIIDIIIDIICOHOHHOHHOHHHHOHOOHHI
private theorem c419904_282175 : Covers 282175 419904 := certified 282175 419904 211631 314928 (by decide) (
    CollatzOneOddWords.append (block ⟨282175,419904⟩ ⟨211631,314928⟩ ⟨18059204,26873856⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282175,419904⟩ ⟨18059204,26873856⟩ ⟨243799253,362797056⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282175,419904⟩ ⟨243799253,362797056⟩ ⟨2142767,3188646⟩ "OHHHHHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282175,419904⟩ ⟨2142767,3188646⟩ ⟨91424710,136048896⟩ "ICODDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282175,419904⟩ ⟨91424710,136048896⟩ ⟨128420990,191102976⟩ "DDDIIIIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282175,419904⟩ ⟨128420990,191102976⟩ ⟨114151988,169869312⟩ "IIIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282175,419904⟩ ⟨114151988,169869312⟩ ⟨1003289,1492992⟩ "HHOHHOHHHH" (by decide +kernel)) (
    block ⟨282175,419904⟩ ⟨1003289,1492992⟩ ⟨282175,419904⟩ "OHOOHHI" (by decide +kernel)))))))))
private theorem c139968_2239 : Covers 2239 139968 := three 2239 139968 c419904_2239 c419904_142207 c419904_282175
-- row 48895 419904 DDDDIICOHOOOOHHHOOOHHOHODDIIDDIDDDIIIIDDDIDIIIICOHHOHHHOOHHHHOHOOHHI
private theorem c419904_48895 : Covers 48895 419904 := certified 48895 419904 38633 331776 (by decide) (
    CollatzOneOddWords.append (block ⟨48895,419904⟩ ⟨38633,331776⟩ ⟨927191,7962624⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48895,419904⟩ ⟨927191,7962624⟩ ⟨660082,5668704⟩ "OOOHHHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48895,419904⟩ ⟨660082,5668704⟩ ⟨2640332,22674816⟩ "HOHODDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48895,419904⟩ ⟨2640332,22674816⟩ ⟨11126332,95551488⟩ "IDDDIIIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48895,419904⟩ ⟨11126332,95551488⟩ ⟨13186762,113246208⟩ "DIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨48895,419904⟩ ⟨13186762,113246208⟩ ⟨347698,2985984⟩ "HOHHHOOHHH" (by decide +kernel)) (
    block ⟨48895,419904⟩ ⟨347698,2985984⟩ ⟨48895,419904⟩ "HOHOOHHI" (by decide +kernel))))))))
-- row 188863 1259712 DDDDIICOHOOOOHHHOOOHHOHODDIIDDIDDDIIIIDDDIDIIIIICOHHOOHHHOOHHHHOHOOHHI
private theorem c1259712_188863 : Covers 188863 1259712 := certified 188863 1259712 149225 995328 (by decide) (
    CollatzOneOddWords.append (block ⟨188863,1259712⟩ ⟨149225,995328⟩ ⟨3581399,23887872⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨188863,1259712⟩ ⟨3581399,23887872⟩ ⟨2549650,17006112⟩ "OOOHHHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨188863,1259712⟩ ⟨2549650,17006112⟩ ⟨10198604,68024448⟩ "HOHODDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨188863,1259712⟩ ⟨10198604,68024448⟩ ⟨42976828,286654464⟩ "IDDDIIIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨188863,1259712⟩ ⟨42976828,286654464⟩ ⟨67913996,452984832⟩ "DIDIIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨188863,1259712⟩ ⟨67913996,452984832⟩ ⟨5372104,35831808⟩ "HHOOHHHOOH" (by decide +kernel)) (
    block ⟨188863,1259712⟩ ⟨5372104,35831808⟩ ⟨188863,1259712⟩ "HHHOHOOHHI" (by decide +kernel))))))))
-- row 608767 1259712 ODDDDIICOHOOOOHHHOOHHHHH
private theorem c1259712_608767 : Covers 608767 1259712 := certified 608767 1259712 570075 1179648 (by decide) (
    CollatzOneOddWords.append (block ⟨608767,1259712⟩ ⟨570075,1179648⟩ ⟨13681807,28311552⟩ "ODDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨608767,1259712⟩ ⟨13681807,28311552⟩ ⟨9740272,20155392⟩ "OOOOHHHOOH" (by decide +kernel)) (
    block ⟨608767,1259712⟩ ⟨9740272,20155392⟩ ⟨608767,1259712⟩ "HHHH" (by decide +kernel))))
-- row 1028671 1259712 DDIDIDDIICOHCOHOOOHHOHCOHHHHIDDDIICOHCOHHHHIDIDIDIIDIIIDDIDIDIICOHOHOHOOHOOOOHCOHOHHHHIIIII
private theorem c1259712_1028671 : Covers 1028671 1259712 := certified 1028671 1259712 609584 746496 (by decide) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨609584,746496⟩ ⟨11559513,14155776⟩ "DDIDIDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨11559513,14155776⟩ ⟨16458761,20155392⟩ "OHCOHOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨16458761,20155392⟩ ⟨4629026,5668704⟩ "OHCOHHHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨4629026,5668704⟩ ⟨41661232,51018336⟩ "DDIICOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨41661232,51018336⟩ ⟨8229377,10077696⟩ "HHHIDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨8229377,10077696⟩ ⟨11559505,14155776⟩ "IDIIIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨11559505,14155776⟩ ⟨13004443,15925248⟩ "DIICOHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨13004443,15925248⟩ ⟨166644842,204073344⟩ "OOHOOOOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1028671,1259712⟩ ⟨166644842,204073344⟩ ⟨1543007,1889568⟩ "HOHHHHIIII" (by decide +kernel)) (
    block ⟨1028671,1259712⟩ ⟨1543007,1889568⟩ ⟨1028671,1259712⟩ "I" (by decide +kernel)))))))))))
private theorem c419904_188863 : Covers 188863 419904 := three 188863 419904 c1259712_188863 c1259712_608767 c1259712_1028671
-- row 328831 419904 DDDDDIDIICOHOHCOHHOOHCOHHOHHIDIIDDDIDIDDIIDIIIICOHHOHHOOHHOOHHOHHI
private theorem c419904_328831 : Covers 328831 419904 := certified 328831 419904 194863 248832 (by decide) (
    CollatzOneOddWords.append (block ⟨328831,419904⟩ ⟨194863,248832⟩ ⟨11085537,14155776⟩ "DDDDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨328831,419904⟩ ⟨11085537,14155776⟩ ⟨15783902,20155392⟩ "OHOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨328831,419904⟩ ⟨15783902,20155392⟩ ⟨4439222,5668704⟩ "HCOHHOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨328831,419904⟩ ⟨4439222,5668704⟩ ⟨56120516,71663616⟩ "IIDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨328831,419904⟩ ⟨56120516,71663616⟩ ⟨22171066,28311552⟩ "IIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨328831,419904⟩ ⟨22171066,28311552⟩ ⟨5261300,6718464⟩ "HOHHOOHHOO" (by decide +kernel)) (
    block ⟨328831,419904⟩ ⟨5261300,6718464⟩ ⟨328831,419904⟩ "HHOHHI" (by decide +kernel))))))))
private theorem c139968_48895 : Covers 48895 139968 := three 48895 139968 c419904_48895 c419904_188863 c419904_328831
-- row 95551 139968 ODDDDIDIDDDDIIDIDIIICOHHHHHHOHOOOHHOHHI
private theorem c139968_95551 : Covers 95551 139968 := certified 95551 139968 71663 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨95551,139968⟩ ⟨71663,104976⟩ ⟨6115268,8957952⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨95551,139968⟩ ⟨6115268,8957952⟩ ⟨8589895,12582912⟩ "DDIIDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨95551,139968⟩ ⟨8589895,12582912⟩ ⟨452983,663552⟩ "COHHHHHHOH" (by decide +kernel)) (
    block ⟨95551,139968⟩ ⟨452983,663552⟩ ⟨95551,139968⟩ "OOOHHOHHI" (by decide +kernel)))))
theorem c46656_2239 : Covers 2239 46656 := three 2239 46656 c139968_2239 c139968_48895 c139968_95551
-- row 10911 41472 ODDDDIICOHOOOOHHOHOOHHHHODDDDIDIIDIICOHOHHHHIIIII
private theorem c41472_10911 : Covers 10911 41472 := certified 10911 41472 9699 36864 (by decide) (
    CollatzOneOddWords.append (block ⟨10911,41472⟩ ⟨9699,36864⟩ ⟨232783,884736⟩ "ODDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10911,41472⟩ ⟨232783,884736⟩ ⟨497168,1889568⟩ "OOOOHHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10911,41472⟩ ⟨497168,1889568⟩ ⟨497173,1889568⟩ "HHHHODDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10911,41472⟩ ⟨497173,1889568⟩ ⟨1325792,5038848⟩ "DIIDIICOHO" (by decide +kernel)) (
    block ⟨10911,41472⟩ ⟨1325792,5038848⟩ ⟨10911,41472⟩ "HHHHIIIII" (by decide +kernel))))))
-- row 24735 41472 ODDIDDIDDIIDDIDIIDIICOHOHHHHHOHHI
private theorem c41472_24735 : Covers 24735 41472 := certified 24735 41472 23479 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨24735,41472⟩ ⟨23479,39366⟩ ⟨667853,1119744⟩ "ODDIDDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24735,41472⟩ ⟨667853,1119744⟩ ⟨938107,1572864⟩ "IDDIDIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24735,41472⟩ ⟨938107,1572864⟩ ⟨148412,248832⟩ "COHOHHHHHO" (by decide +kernel)) (
    block ⟨24735,41472⟩ ⟨148412,248832⟩ ⟨24735,41472⟩ "HHI" (by decide +kernel)))))
-- row 38559 124416 ODDIDIICOHOHOOHHICOHHII
private theorem c124416_38559 : Covers 38559 124416 := certified 38559 124416 34275 110592 (by decide) (
    CollatzOneOddWords.append (block ⟨38559,124416⟩ ⟨34275,110592⟩ ⟨274201,884736⟩ "ODDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨38559,124416⟩ ⟨274201,884736⟩ ⟨173518,559872⟩ "OHOOHHICOH" (by decide +kernel)) (
    block ⟨38559,124416⟩ ⟨173518,559872⟩ ⟨38559,124416⟩ "HII" (by decide +kernel))))
-- row 80031 124416 ODDIDDIIDIIDDDIIDIIICOHHHHOOHOHHI
private theorem c124416_80031 : Covers 80031 124416 := certified 80031 124416 75967 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨80031,124416⟩ ⟨75967,118098⟩ ⟨720281,1119744⟩ "ODDIDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨80031,124416⟩ ⟨720281,1119744⟩ ⟨1011751,1572864⟩ "IDDDIIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨80031,124416⟩ ⟨1011751,1572864⟩ ⟨480188,746496⟩ "COHHHHOOHO" (by decide +kernel)) (
    block ⟨80031,124416⟩ ⟨480188,746496⟩ ⟨80031,124416⟩ "HHI" (by decide +kernel)))))
-- row 121503 1119744 ODDIDDDIICOHCOHHHHOHHIDDDDDIDDIDIICOHOHOOHHOOOOHHICOHOHHHHOHHIDIIIII
private theorem c1119744_121503 : Covers 121503 1119744 := certified 121503 1119744 96003 884736 (by decide) (
    CollatzOneOddWords.append (block ⟨121503,1119744⟩ ⟨96003,884736⟩ ⟨4096137,37748736⟩ "ODDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨121503,1119744⟩ ⟨4096137,37748736⟩ ⟨648022,5971968⟩ "OHCOHHHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨121503,1119744⟩ ⟨648022,5971968⟩ ⟨18432596,169869312⟩ "HIDDDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨121503,1119744⟩ ⟨18432596,169869312⟩ ⟨27648893,254803968⟩ "IDIICOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨121503,1119744⟩ ⟨27648893,254803968⟩ ⟨8748283,80621568⟩ "OHHOOOOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨121503,1119744⟩ ⟨8748283,80621568⟩ ⟨1384006,12754584⟩ "COHOHHHHOH" (by decide +kernel)) (
    block ⟨121503,1119744⟩ ⟨1384006,12754584⟩ ⟨121503,1119744⟩ "HIDIIIII" (by decide +kernel))))))))
-- row 494751 1119744 ODDIDDIDDIIDDIDIDDIIIDIIICOHHHHOHCOHHOOHHHHI
private theorem c1119744_494751 : Covers 494751 1119744 := certified 494751 1119744 469627 1062882 (by decide) (
    CollatzOneOddWords.append (block ⟨494751,1119744⟩ ⟨469627,1062882⟩ ⟨13358285,30233088⟩ "ODDIDDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨494751,1119744⟩ ⟨13358285,30233088⟩ ⟨56291699,127401984⟩ "IDDIDIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨494751,1119744⟩ ⟨56291699,127401984⟩ ⟨12509266,28311552⟩ "IDIIICOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨494751,1119744⟩ ⟨12509266,28311552⟩ ⟨5937016,13436928⟩ "HOHCOHHOOH" (by decide +kernel)) (
    block ⟨494751,1119744⟩ ⟨5937016,13436928⟩ ⟨494751,1119744⟩ "HHHI" (by decide +kernel))))))
-- row 867999 1119744 ODDDDIDIDIICOHOHOHOOOOHODDIIIIDDIDIIIIDIIIICOHHOHHOHHOOHOHHI
private theorem c1119744_867999 : Covers 867999 1119744 := certified 867999 1119744 650999 839808 (by decide) (
    CollatzOneOddWords.append (block ⟨867999,1119744⟩ ⟨650999,839808⟩ ⟨18517313,23887872⟩ "ODDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨867999,1119744⟩ ⟨18517313,23887872⟩ ⟨35153963,45349632⟩ "ICOHOHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨867999,1119744⟩ ⟨35153963,45349632⟩ ⟨46871951,60466176⟩ "OOHODDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨867999,1119744⟩ ⟨46871951,60466176⟩ ⟨65839337,84934656⟩ "DDIDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨867999,1119744⟩ ⟨65839337,84934656⟩ ⟨8229917,10616832⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨867999,1119744⟩ ⟨8229917,10616832⟩ ⟨867999,1119744⟩ "OHHOOHOHHI" (by decide +kernel)))))))
private theorem c373248_121503 : Covers 121503 373248 := three 121503 373248 c1119744_121503 c1119744_494751 c1119744_867999
-- row 245919 373248 DDIICOHOOOHOHHI
private theorem c373248_245919 : Covers 245919 373248 := certified 245919 373248 145730 221184 (by decide) (
    CollatzOneOddWords.append (block ⟨245919,373248⟩ ⟨145730,221184⟩ ⟨1967354,2985984⟩ "DDIICOHOOO" (by decide +kernel)) (
    block ⟨245919,373248⟩ ⟨1967354,2985984⟩ ⟨245919,373248⟩ "HOHHI" (by decide +kernel)))
-- row 370335 373248 ODDDDIDIDIICOHOHOHOOOOHODDIIIIDDIDIIIIDIIICOHHHHOHHOOHOHHI
private theorem c373248_370335 : Covers 370335 373248 := certified 370335 373248 277751 279936 (by decide) (
    CollatzOneOddWords.append (block ⟨370335,373248⟩ ⟨277751,279936⟩ ⟨7900481,7962624⟩ "ODDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨370335,373248⟩ ⟨7900481,7962624⟩ ⟨14998571,15116544⟩ "ICOHOHOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨370335,373248⟩ ⟨14998571,15116544⟩ ⟨19998095,20155392⟩ "OOHODDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨370335,373248⟩ ⟨19998095,20155392⟩ ⟨28090601,28311552⟩ "DDIDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨370335,373248⟩ ⟨28090601,28311552⟩ ⟨2633494,2654208⟩ "IICOHHHHOH" (by decide +kernel)) (
    block ⟨370335,373248⟩ ⟨2633494,2654208⟩ ⟨370335,373248⟩ "HOOHOHHI" (by decide +kernel)))))))
private theorem c124416_121503 : Covers 121503 124416 := three 121503 124416 c373248_121503 c373248_245919 c373248_370335
private theorem c41472_38559 : Covers 38559 41472 := three 38559 41472 c124416_38559 c124416_80031 c124416_121503
theorem c13824_10911 : Covers 10911 13824 := three 10911 13824 c41472_10911 c41472_24735 c41472_38559
-- row 375 864 DDIII
private theorem c864_375 : Covers 375 864 := certified 375 864 317 729 (by decide) (
    block ⟨375,864⟩ ⟨317,729⟩ ⟨375,864⟩ "DDIII" (by decide +kernel))
-- row 807 5184 ODDDDIIDIDDDDIICOHOOOOHHHOHHHHIIDIDDDDDIDIDIIIICOHHOHHHHHOHHI
private theorem c5184_807 : Covers 807 5184 := certified 807 5184 681 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨807,5184⟩ ⟨681,4374⟩ ⟨19378,124416⟩ "ODDDDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨807,5184⟩ ⟨19378,124416⟩ ⟨348803,2239488⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨807,5184⟩ ⟨348803,2239488⟩ ⟨9197,59049⟩ "OOHHHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨807,5184⟩ ⟨9197,59049⟩ ⟨116245,746496⟩ "IIDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨807,5184⟩ ⟨116245,746496⟩ ⟨137770,884736⟩ "DIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨807,5184⟩ ⟨137770,884736⟩ ⟨1211,7776⟩ "HOHHHHHOHH" (by decide +kernel)) (
    block ⟨807,5184⟩ ⟨1211,7776⟩ ⟨807,5184⟩ "I" (by decide +kernel))))))))
-- row 2535 15552 DDDIDIDDDIDIIDIICOHOHHHHIDDDDDDIICOHOOOOOOHHHHOHHHHHHIIDIII
private theorem c15552_2535 : Covers 2535 15552 := certified 2535 15552 2140 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨2535,15552⟩ ⟨2140,13122⟩ ⟨81157,497664⟩ "DDDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2535,15552⟩ ⟨81157,497664⟩ ⟨216416,1327104⟩ "DIIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2535,15552⟩ ⟨216416,1327104⟩ ⟨288544,1769472⟩ "HHHHIDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2535,15552⟩ ⟨288544,1769472⟩ ⟨2921507,17915904⟩ "DIICOHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2535,15552⟩ ⟨2921507,17915904⟩ ⟨77032,472392⟩ "OOHHHHOHHH" (by decide +kernel)) (
    block ⟨2535,15552⟩ ⟨77032,472392⟩ ⟨2535,15552⟩ "HHHIIDIII" (by decide +kernel)))))))
-- row 7719 15552 ODDIDDDDDIICOHCOHHOOHHIDIIIDDDIIIIDIIICOHHHHOHHOHCOHHII
private theorem c15552_7719 : Covers 7719 15552 := certified 7719 15552 6513 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨7719,15552⟩ ⟨6513,13122⟩ ⟨555797,1119744⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7719,15552⟩ ⟨555797,1119744⟩ ⟨2110292,4251528⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7719,15552⟩ ⟨2110292,4251528⟩ ⟨1667384,3359232⟩ "HHIDIIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7719,15552⟩ ⟨1667384,3359232⟩ ⟨878288,1769472⟩ "IIIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7719,15552⟩ ⟨878288,1769472⟩ ⟨46317,93312⟩ "HHHHOHHOHC" (by decide +kernel)) (
    block ⟨7719,15552⟩ ⟨46317,93312⟩ ⟨7719,15552⟩ "OHHII" (by decide +kernel)))))))
-- row 12903 15552 COHCOHOHHI
private theorem c15552_12903 : Covers 12903 15552 := certified 12903 15552 10195 12288 (by decide) (
    block ⟨12903,15552⟩ ⟨10195,12288⟩ ⟨12903,15552⟩ "COHCOHOHHI" (by decide +kernel))
private theorem c5184_2535 : Covers 2535 5184 := three 2535 5184 c15552_2535 c15552_7719 c15552_12903
-- row 4263 5184 ODDDDIDDIIIDIIICOHHHHOHCOHHII
private theorem c5184_4263 : Covers 4263 5184 := certified 4263 5184 3597 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨4263,5184⟩ ⟨3597,4374⟩ ⟨102323,124416⟩ "ODDDDIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4263,5184⟩ ⟨102323,124416⟩ ⟨22738,27648⟩ "IDIIICOHHH" (by decide +kernel)) (
    block ⟨4263,5184⟩ ⟨22738,27648⟩ ⟨4263,5184⟩ "HOHCOHHII" (by decide +kernel))))
private theorem c1728_807 : Covers 807 1728 := three 807 1728 c5184_807 c5184_2535 c5184_4263
-- row 1671 3456 DDIDIII
private theorem c3456_1671 : Covers 1671 3456 := certified 1671 3456 1058 2187 (by decide) (
    block ⟨1671,3456⟩ ⟨1058,2187⟩ ⟨1671,3456⟩ "DDIDIII" (by decide +kernel))
-- row 3399 3456 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c3456_3399 : Covers 3399 3456 := certified 3399 3456 2869 2916 (by decide) (
    CollatzOneOddWords.append (block ⟨3399,3456⟩ ⟨2869,2916⟩ ⟨163209,165888⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3399,3456⟩ ⟨163209,165888⟩ ⟨68853,69984⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3399,3456⟩ ⟨68853,69984⟩ ⟨7649,7776⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨3399,3456⟩ ⟨7649,7776⟩ ⟨3399,3456⟩ "II" (by decide +kernel)))))
private theorem c1728_1671 : Covers 1671 1728 := two 1671 1728 c3456_1671 c3456_3399
private theorem c864_807 : Covers 807 864 := two 807 864 c1728_807 c1728_1671
theorem c432_375 : Covers 375 432 := two 375 432 c864_375 c864_807
-- row 327 10368 DDDIDDDIICOHCOHHHHICOHHHHIDIDIII
private theorem c10368_327 : Covers 327 10368 := certified 327 10368 277 8748 (by decide) (
    CollatzOneOddWords.append (block ⟨327,10368⟩ ⟨277,8748⟩ ⟨15753,497664⟩ "DDDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨327,10368⟩ ⟨15753,497664⟩ ⟨6645,209952⟩ "OHCOHHHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨327,10368⟩ ⟨6645,209952⟩ ⟨737,23328⟩ "OHHHHIDIDI" (by decide +kernel)) (
    block ⟨327,10368⟩ ⟨737,23328⟩ ⟨327,10368⟩ "II" (by decide +kernel)))))
-- row 5511 10368 DDIDIII
private theorem c10368_5511 : Covers 5511 10368 := certified 5511 10368 3488 6561 (by decide) (
    block ⟨5511,10368⟩ ⟨3488,6561⟩ ⟨5511,10368⟩ "DDIDIII" (by decide +kernel))
private theorem c5184_327 : Covers 327 5184 := two 327 5184 c10368_327 c10368_5511
-- row 2919 5184 ODDIDDDDDIICOHCOHHOOHHIDIIIDIDIIIIICOHHOOHHHHI
private theorem c5184_2919 : Covers 2919 5184 := certified 2919 5184 2463 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨2919,5184⟩ ⟨2463,4374⟩ ⟨210197,373248⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2919,5184⟩ ⟨210197,373248⟩ ⟨798092,1417176⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2919,5184⟩ ⟨798092,1417176⟩ ⟨210194,373248⟩ "HHIDIIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2919,5184⟩ ⟨210194,373248⟩ ⟨46709,82944⟩ "IIIIICOHHO" (by decide +kernel)) (
    block ⟨2919,5184⟩ ⟨46709,82944⟩ ⟨2919,5184⟩ "OHHHHI" (by decide +kernel))))))
theorem c2592_327 : Covers 327 2592 := two 327 2592 c5184_327 c5184_2919
-- row 7423 15552 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHIDIIDIDDIDDIIDIIICOHHHHOOHHOHHI
theorem c15552_7423 : Covers 7423 15552 := certified 7423 15552 5567 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨7423,15552⟩ ⟨5567,11664⟩ ⟨356323,746496⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7423,15552⟩ ⟨356323,746496⟩ ⟨3044060,6377292⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7423,15552⟩ ⟨3044060,6377292⟩ ⟨901940,1889568⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7423,15552⟩ ⟨901940,1889568⟩ ⟨100214,209952⟩ "HHOHHIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7423,15552⟩ ⟨100214,209952⟩ ⟨422297,884736⟩ "IDDIDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7423,15552⟩ ⟨422297,884736⟩ ⟨118772,248832⟩ "IICOHHHHOO" (by decide +kernel)) (
    block ⟨7423,15552⟩ ⟨118772,248832⟩ ⟨7423,15552⟩ "HHOHHI" (by decide +kernel))))))))
-- row 423 432 DDDDIICOHODDIICOHCOHOHHHHIIIICOHHII
theorem c432_423 : Covers 423 432 := certified 423 432 212 216 (by decide) (
    CollatzOneOddWords.append (block ⟨423,432⟩ ⟨212,216⟩ ⟨5087,5184⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨423,432⟩ ⟨5087,5184⟩ ⟨45781,46656⟩ "DDIICOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨423,432⟩ ⟨45781,46656⟩ ⟨2541,2592⟩ "OHHHHIIIIC" (by decide +kernel)) (
    block ⟨423,432⟩ ⟨2541,2592⟩ ⟨423,432⟩ "OHHII" (by decide +kernel)))))
-- row 267 864 DIDII
private theorem c864_267 : Covers 267 864 := certified 267 864 226 729 (by decide) (
    block ⟨267,864⟩ ⟨226,729⟩ ⟨267,864⟩ "DIDII" (by decide +kernel))
-- row 555 864 DIDII
private theorem c864_555 : Covers 555 864 := certified 555 864 469 729 (by decide) (
    block ⟨555,864⟩ ⟨469,729⟩ ⟨555,864⟩ "DIDII" (by decide +kernel))
-- row 843 864 DIDII
private theorem c864_843 : Covers 843 864 := certified 843 864 712 729 (by decide) (
    block ⟨843,864⟩ ⟨712,729⟩ ⟨843,864⟩ "DIDII" (by decide +kernel))
theorem c288_267 : Covers 267 288 := three 267 288 c864_267 c864_555 c864_843
-- row 367 432 COH
theorem c432_367 : Covers 367 432 := certified 367 432 163 192 (by decide) (
    block ⟨367,432⟩ ⟨163,192⟩ ⟨367,432⟩ "COH" (by decide +kernel))
end CollatzOneOddTable
