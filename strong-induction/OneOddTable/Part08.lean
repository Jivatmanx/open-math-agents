import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 63 1296 OODDDDIDDDIDIDIIICOHHHHHHHOHCOHHII
private theorem c1296_63 : Covers 63 1296 := certified 63 1296 47 972 (by decide) (
    CollatzOneOddWords.append (block ⟨63,1296⟩ ⟨47,972⟩ ⟨9128,186624⟩ "OODDDDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨63,1296⟩ ⟨9128,186624⟩ ⟨10816,221184⟩ "IDIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨63,1296⟩ ⟨10816,221184⟩ ⟨572,11664⟩ "HHHHHHOHCO" (by decide +kernel)) (
    block ⟨63,1296⟩ ⟨572,11664⟩ ⟨63,1296⟩ "HHII" (by decide +kernel)))))
-- row 495 34992 OOODDDDDDIICOHOOOOOOHHOHHHCOHHHHIDIDIDDDDIIIIDIIIICOHHOHHOHHOHOHOHHI
private theorem c34992_495 : Covers 495 34992 := certified 495 34992 463 32768 (by decide) (
    CollatzOneOddWords.append (block ⟨495,34992⟩ ⟨463,32768⟩ ⟨66773,4718592⟩ "OOODDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨495,34992⟩ ⟨66773,4718592⟩ ⟨1140884,80621568⟩ "ICOHOOOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨495,34992⟩ ⟨1140884,80621568⟩ ⟨60164,4251528⟩ "HHOHHHCOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨495,34992⟩ ⟨60164,4251528⟩ ⟨142600,10077696⟩ "HHIDIDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨495,34992⟩ ⟨142600,10077696⟩ ⟨22255,1572864⟩ "DIIIIDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨495,34992⟩ ⟨22255,1572864⟩ ⟨3521,248832⟩ "COHHOHHOHH" (by decide +kernel)) (
    block ⟨495,34992⟩ ⟨3521,248832⟩ ⟨495,34992⟩ "OHOHOHHI" (by decide +kernel))))))))
-- row 12159 34992 OODDDDIDIDDDIICOHOOOHOHHHHOHOHHHHII
private theorem c34992_12159 : Covers 12159 34992 := certified 12159 34992 9607 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨12159,34992⟩ ⟨9607,27648⟩ ⟨614882,1769472⟩ "OODDDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12159,34992⟩ ⟨614882,1769472⟩ ⟨8300906,23887872⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12159,34992⟩ ⟨8300906,23887872⟩ ⟨218872,629856⟩ "HOHHHHOHOH" (by decide +kernel)) (
    block ⟨12159,34992⟩ ⟨218872,629856⟩ ⟨12159,34992⟩ "HHHII" (by decide +kernel)))))
-- row 23823 34992 CODDDDIIDDIICOHOOHOHHOOOHHIDIIICOHHHHIDDDIIDDIDDIDIICOHOHOOHHOHOHHOHHIDIDDDIICOHCOHHHHIDIDIDIIIIIDDDIICOHCOHHHCOHOHCOHOHHHHIIII
private theorem c34992_23823 : Covers 23823 34992 := certified 23823 34992 15883 23328 (by decide) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨15883,23328⟩ ⟨2033036,2985984⟩ "CODDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨2033036,2985984⟩ ⟨1715374,2519424⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨1715374,2519424⟩ ⟨428843,629856⟩ "HOOOHHIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨428843,629856⟩ ⟨214420,314928⟩ "ICOHHHHIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨214420,314928⟩ ⟨2710682,3981312⟩ "DIIDDIDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨2710682,3981312⟩ ⟨2287138,3359232⟩ "IICOHOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨2287138,3359232⟩ ⟨80407,118098⟩ "HOHOHHOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨80407,118098⟩ ⟨857671,1259712⟩ "DIDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨857671,1259712⟩ ⟨428834,629856⟩ "COHHHHIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨428834,629856⟩ ⟨602360,884736⟩ "IDIIIIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨602360,884736⟩ ⟨338827,497664⟩ "IICOHCOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨23823,34992⟩ ⟨338827,497664⟩ ⟨964864,1417176⟩ "COHOHCOHOH" (by decide +kernel)) (
    block ⟨23823,34992⟩ ⟨964864,1417176⟩ ⟨23823,34992⟩ "HHHIIII" (by decide +kernel))))))))))))))
private theorem c11664_495 : Covers 495 11664 := three 495 11664 c34992_495 c34992_12159 c34992_23823
-- row 4383 11664 ODDIICOHOOHOHOHHI
private theorem c11664_4383 : Covers 4383 11664 := certified 4383 11664 3463 9216 (by decide) (
    CollatzOneOddWords.append (block ⟨4383,11664⟩ ⟨3463,9216⟩ ⟨46754,124416⟩ "ODDIICOHOO" (by decide +kernel)) (
    block ⟨4383,11664⟩ ⟨46754,124416⟩ ⟨4383,11664⟩ "HOHOHHI" (by decide +kernel)))
-- row 8271 11664 CODDDDIIDDIICOHOOHOHHOOOHHIDIIICOHHHHIDIDIDDIDIDIDIICOHOHOHOHCOHCOHHHHIDIDIDIIIIDDIICOHOOHCOHCOHOHHHHIIIICOHHII
private theorem c11664_8271 : Covers 8271 11664 := certified 8271 11664 5515 7776 (by decide) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨5515,7776⟩ ⟨705932,995328⟩ "CODDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨705932,995328⟩ ⟨595630,839808⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨595630,839808⟩ ⟨148907,209952⟩ "HOOOHHIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨148907,209952⟩ ⟨24817,34992⟩ "ICOHHHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨24817,34992⟩ ⟨313730,442368⟩ "DIDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨313730,442368⟩ ⟨264710,373248⟩ "IICOHOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨264710,373248⟩ ⟨83756,118098⟩ "HCOHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨83756,118098⟩ ⟨39215,55296⟩ "IDIDIDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨39215,55296⟩ ⟨176467,248832⟩ "DDIICOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨176467,248832⟩ ⟨167506,236196⟩ "COHCOHOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8271,11664⟩ ⟨167506,236196⟩ ⟨12407,17496⟩ "HIIIICOHHI" (by decide +kernel)) (
    block ⟨8271,11664⟩ ⟨12407,17496⟩ ⟨8271,11664⟩ "I" (by decide +kernel)))))))))))))
private theorem c3888_495 : Covers 495 3888 := three 495 3888 c11664_495 c11664_4383 c11664_8271
-- row 1791 3888 DDDDIIDDDDDDIICOHOOOOOOHOHHHHOHHIDIIDIICOHOHHHHIIII
private theorem c3888_1791 : Covers 1791 3888 := certified 1791 3888 896 1944 (by decide) (
    CollatzOneOddWords.append (block ⟨1791,3888⟩ ⟨896,1944⟩ ⟨101936,221184⟩ "DDDDIIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1791,3888⟩ ⟨101936,221184⟩ ⟨1376135,2985984⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1791,3888⟩ ⟨1376135,2985984⟩ ⟨326564,708588⟩ "OOOHOHHHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1791,3888⟩ ⟨326564,708588⟩ ⟨129009,279936⟩ "HHIDIIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1791,3888⟩ ⟨129009,279936⟩ ⟨2687,5832⟩ "OHOHHHHIII" (by decide +kernel)) (
    block ⟨1791,3888⟩ ⟨2687,5832⟩ ⟨1791,3888⟩ "I" (by decide +kernel)))))))
-- row 3087 34992 DDDDIIIIDDDIICOHOOOHHOHHHCOHHII
private theorem c34992_3087 : Covers 3087 34992 := certified 3087 34992 1544 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨3087,34992⟩ ⟨1544,17496⟩ ⟨19516,221184⟩ "DDDDIIIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3087,34992⟩ ⟨19516,221184⟩ ⟨65866,746496⟩ "DIICOHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3087,34992⟩ ⟨65866,746496⟩ ⟨4631,52488⟩ "HOHHHCOHHI" (by decide +kernel)) (
    block ⟨3087,34992⟩ ⟨4631,52488⟩ ⟨3087,34992⟩ "I" (by decide +kernel)))))
-- row 14751 34992 ODDIDDDIICOHCOHHHHOHOHOHHI
private theorem c34992_14751 : Covers 14751 34992 := certified 14751 34992 11655 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨14751,34992⟩ ⟨11655,27648⟩ ⟨497289,1179648⟩ "ODDIDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14751,34992⟩ ⟨497289,1179648⟩ ⟨78673,186624⟩ "OHCOHHHHOH" (by decide +kernel)) (
    block ⟨14751,34992⟩ ⟨78673,186624⟩ ⟨14751,34992⟩ "OHOHHI" (by decide +kernel))))
-- row 26415 34992 ODDDDIDIDIDIDDIDIIICOHHHHHOHOOHOHOHHI
private theorem c34992_26415 : Covers 26415 34992 := certified 26415 34992 19811 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨26415,34992⟩ ⟨19811,26244⟩ ⟨563521,746496⟩ "ODDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26415,34992⟩ ⟨563521,746496⟩ ⟨3562005,4718592⟩ "DIDDIDIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨26415,34992⟩ ⟨3562005,4718592⟩ ⟨281762,373248⟩ "OHHHHHOHOO" (by decide +kernel)) (
    block ⟨26415,34992⟩ ⟨281762,373248⟩ ⟨26415,34992⟩ "HOHOHHI" (by decide +kernel)))))
private theorem c11664_3087 : Covers 3087 11664 := three 3087 11664 c34992_3087 c34992_14751 c34992_26415
-- row 6975 11664 DDDDIIIDDIICOHCOHOHHOHHICOHHII
private theorem c11664_6975 : Covers 6975 11664 := certified 6975 11664 3488 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨6975,11664⟩ ⟨3488,5832⟩ ⟨44093,73728⟩ "DDDDIIIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6975,11664⟩ ⟨44093,73728⟩ ⟨55805,93312⟩ "ICOHCOHOHH" (by decide +kernel)) (
    block ⟨6975,11664⟩ ⟨55805,93312⟩ ⟨6975,11664⟩ "OHHICOHHII" (by decide +kernel))))
-- row 10863 11664 ODDDDIICOHCOHHOHHHOHHI
private theorem c11664_10863 : Covers 10863 11664 := certified 10863 11664 8583 9216 (by decide) (
    CollatzOneOddWords.append (block ⟨10863,11664⟩ ⟨8583,9216⟩ ⟨205999,221184⟩ "ODDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10863,11664⟩ ⟨205999,221184⟩ ⟨32590,34992⟩ "COHHOHHHOH" (by decide +kernel)) (
    block ⟨10863,11664⟩ ⟨32590,34992⟩ ⟨10863,11664⟩ "HI" (by decide +kernel))))
private theorem c3888_3087 : Covers 3087 3888 := three 3087 3888 c11664_3087 c11664_6975 c11664_10863
private theorem c1296_495 : Covers 495 1296 := three 495 1296 c3888_495 c3888_1791 c3888_3087
-- row 927 1296 DDIDIICOHOHCOHHII
private theorem c1296_927 : Covers 927 1296 := certified 927 1296 464 648 (by decide) (
    CollatzOneOddWords.append (block ⟨927,1296⟩ ⟨464,648⟩ ⟨3710,5184⟩ "DDIDIICOHO" (by decide +kernel)) (
    block ⟨927,1296⟩ ⟨3710,5184⟩ ⟨927,1296⟩ "HCOHHII" (by decide +kernel)))
theorem c432_63 : Covers 63 432 := three 63 432 c1296_63 c1296_495 c1296_927
-- row 87 2592 DDIII
private theorem c2592_87 : Covers 87 2592 := certified 87 2592 74 2187 (by decide) (
    block ⟨87,2592⟩ ⟨74,2187⟩ ⟨87,2592⟩ "DDIII" (by decide +kernel))
-- row 1383 69984 DDDDDDDIICOHCOHHOOOOHHIDIIIIICOHHOOHHOHHHHI
private theorem c69984_1383 : Covers 1383 69984 := certified 1383 69984 1093 55296 (by decide) (
    CollatzOneOddWords.append (block ⟨1383,69984⟩ ⟨1093,55296⟩ ⟨186537,9437184⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1383,69984⟩ ⟨186537,9437184⟩ ⟨796796,40310784⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1383,69984⟩ ⟨796796,40310784⟩ ⟨104925,5308416⟩ "HHIDIIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1383,69984⟩ ⟨104925,5308416⟩ ⟨8300,419904⟩ "OHHOOHHOHH" (by decide +kernel)) (
    block ⟨1383,69984⟩ ⟨8300,419904⟩ ⟨1383,69984⟩ "HHI" (by decide +kernel))))))
-- row 24711 69984 DDDDDDDIIIDDIICOHOOHOOOHOOHOOHHHHHHIDDDDIDIDDIIIIIDIIICOHHHHOHHHOOOHCOHHII
private theorem c69984_24711 : Covers 24711 69984 := certified 24711 69984 16474 46656 (by decide) (
    CollatzOneOddWords.append (block ⟨24711,69984⟩ ⟨16474,46656⟩ ⟨624791,1769472⟩ "DDDDDDDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24711,69984⟩ ⟨624791,1769472⟩ ⟨2811559,7962624⟩ "DDIICOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24711,69984⟩ ⟨2811559,7962624⟩ ⟨6004768,17006112⟩ "OOOHOOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24711,69984⟩ ⟨6004768,17006112⟩ ⟨2001584,5668704⟩ "HHHHHIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24711,69984⟩ ⟨2001584,5668704⟩ ⟨937183,2654208⟩ "IDIDDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24711,69984⟩ ⟨937183,2654208⟩ ⟨156197,442368⟩ "DIIICOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨24711,69984⟩ ⟨156197,442368⟩ ⟨222404,629856⟩ "OHHHOOOHCO" (by decide +kernel)) (
    block ⟨24711,69984⟩ ⟨222404,629856⟩ ⟨24711,69984⟩ "HHII" (by decide +kernel)))))))))
-- row 48039 69984 COHOHOOOHCOHHII
private theorem c69984_48039 : Covers 48039 69984 := certified 48039 69984 33739 49152 (by decide) (
    CollatzOneOddWords.append (block ⟨48039,69984⟩ ⟨33739,49152⟩ ⟨288237,419904⟩ "COHOHOOOHC" (by decide +kernel)) (
    block ⟨48039,69984⟩ ⟨288237,419904⟩ ⟨48039,69984⟩ "OHHII" (by decide +kernel)))
private theorem c23328_1383 : Covers 1383 23328 := three 1383 23328 c69984_1383 c69984_24711 c69984_48039
-- row 9159 23328 DDDDDIDIIICOHHHHHOOOHCOHHII
private theorem c23328_9159 : Covers 9159 23328 := certified 9159 23328 6106 15552 (by decide) (
    CollatzOneOddWords.append (block ⟨9159,23328⟩ ⟨6106,15552⟩ ⟨77191,196608⟩ "DDDDDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9159,23328⟩ ⟨77191,196608⟩ ⟨36638,93312⟩ "COHHHHHOOO" (by decide +kernel)) (
    block ⟨9159,23328⟩ ⟨36638,93312⟩ ⟨9159,23328⟩ "HCOHHII" (by decide +kernel))))
-- row 16935 23328 DDDIICOHCOHHOOHHICOHHII
private theorem c23328_16935 : Covers 16935 23328 := certified 16935 23328 10036 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨16935,23328⟩ ⟨10036,13824⟩ ⟨361292,497664⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨16935,23328⟩ ⟨361292,497664⟩ ⟨76210,104976⟩ "HHOOHHICOH" (by decide +kernel)) (
    block ⟨16935,23328⟩ ⟨76210,104976⟩ ⟨16935,23328⟩ "HII" (by decide +kernel))))
private theorem c7776_1383 : Covers 1383 7776 := three 1383 7776 c23328_1383 c23328_9159 c23328_16935
-- row 3975 23328 OOOHOOOHCOHHII
private theorem c23328_3975 : Covers 3975 23328 := certified 3975 23328 2791 16384 (by decide) (
    CollatzOneOddWords.append (block ⟨3975,23328⟩ ⟨2791,16384⟩ ⟨35780,209952⟩ "OOOHOOOHCO" (by decide +kernel)) (
    block ⟨3975,23328⟩ ⟨35780,209952⟩ ⟨3975,23328⟩ "HHII" (by decide +kernel)))
-- row 11751 23328 DDDDDIICOHCOHHOOOOHHIDIIIIICOHHOOHHICOHHII
private theorem c23328_11751 : Covers 11751 23328 := certified 11751 23328 6964 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨11751,23328⟩ ⟨6964,13824⟩ ⟨222847,442368⟩ "DDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11751,23328⟩ ⟨222847,442368⟩ ⟨317297,629856⟩ "COHHOOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11751,23328⟩ ⟨317297,629856⟩ ⟨125350,248832⟩ "IDIIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11751,23328⟩ ⟨125350,248832⟩ ⟨26441,52488⟩ "HOOHHICOHH" (by decide +kernel)) (
    block ⟨11751,23328⟩ ⟨26441,52488⟩ ⟨11751,23328⟩ "II" (by decide +kernel))))))
-- row 19527 69984 DDDIDIICOHOHCOHHOOHHICOHHII
private theorem c69984_19527 : Covers 19527 69984 := certified 19527 69984 11572 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨19527,69984⟩ ⟨11572,41472⟩ ⟨123433,442368⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19527,69984⟩ ⟨123433,442368⟩ ⟨58583,209952⟩ "OHCOHHOOHH" (by decide +kernel)) (
    block ⟨19527,69984⟩ ⟨58583,209952⟩ ⟨19527,69984⟩ "ICOHHII" (by decide +kernel))))
-- row 42855 209952 DDDDIDDDIIDDIDDIDIICOHOHOOHHICOHOHOOHHICOHOHHHHHHIDIII
private theorem c209952_42855 : Covers 42855 209952 := certified 42855 209952 21428 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨42855,209952⟩ ⟨21428,104976⟩ ⟨812675,3981312⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42855,209952⟩ ⟨812675,3981312⟩ ⟨15410721,75497472⟩ "DDIDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42855,209952⟩ ⟨15410721,75497472⟩ ⟨9752097,47775744⟩ "OHOHOOHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42855,209952⟩ ⟨9752097,47775744⟩ ⟨6171249,30233088⟩ "OHOHOOHHIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨42855,209952⟩ ⟨6171249,30233088⟩ ⟨72319,354294⟩ "OHOHHHHHHI" (by decide +kernel)) (
    block ⟨42855,209952⟩ ⟨72319,354294⟩ ⟨42855,209952⟩ "DIII" (by decide +kernel)))))))
-- row 112839 209952 COHOOOHHOOHCOHHII
private theorem c209952_112839 : Covers 112839 209952 := certified 112839 209952 105667 196608 (by decide) (
    CollatzOneOddWords.append (block ⟨112839,209952⟩ ⟨105667,196608⟩ ⟨451358,839808⟩ "COHOOOHHOO" (by decide +kernel)) (
    block ⟨112839,209952⟩ ⟨451358,839808⟩ ⟨112839,209952⟩ "HCOHHII" (by decide +kernel)))
-- row 182823 209952 DDDDDIDDDIIDDDIDIIDIIICOHHHHOOOHHOHHOHOHOOHODDIIDDDDIIIDIIDIIIICOHHOHHOOOOHHOHHHHI
private theorem c209952_182823 : Covers 182823 209952 := certified 182823 209952 102838 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨102838,118098⟩ ⟨11700677,13436928⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨11700677,13436928⟩ ⟨49306553,56623104⟩ "IDDDIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨49306553,56623104⟩ ⟨13867469,15925248⟩ "IICOHHHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨13867469,15925248⟩ ⟨1096939,1259712⟩ "OHHOHHOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨1096939,1259712⟩ ⟨13163276,15116544⟩ "OOHODDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨13163276,15116544⟩ ⟨18489977,21233664⟩ "DDIIIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨18489977,21233664⟩ ⟨2311247,2654208⟩ "IIICOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨182823,209952⟩ ⟨2311247,2654208⟩ ⟨548470,629856⟩ "OOOOHHOHHH" (by decide +kernel)) (
    block ⟨182823,209952⟩ ⟨548470,629856⟩ ⟨182823,209952⟩ "HI" (by decide +kernel))))))))))
private theorem c69984_42855 : Covers 42855 69984 := three 42855 69984 c209952_42855 c209952_112839 c209952_182823
-- row 66183 69984 DDDDIDDDIIIDDDIICOHCOHHHCOHHHHHODDIDDIDIICOHOHOOHHICOHOHHHHHHIDIII
private theorem c69984_66183 : Covers 66183 69984 := certified 66183 69984 33092 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨66183,69984⟩ ⟨33092,34992⟩ ⟨1255043,1327104⟩ "DDDDIDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨66183,69984⟩ ⟨1255043,1327104⟩ ⟨20080677,21233664⟩ "IDDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨66183,69984⟩ ⟨20080677,21233664⟩ ⟨1058942,1119744⟩ "OHHHCOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨66183,69984⟩ ⟨1058942,1119744⟩ ⟨7530257,7962624⟩ "HODDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨66183,69984⟩ ⟨7530257,7962624⟩ ⟨4765241,5038848⟩ "ICOHOHOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨66183,69984⟩ ⟨4765241,5038848⟩ ⟨335056,354294⟩ "ICOHOHHHHH" (by decide +kernel)) (
    block ⟨66183,69984⟩ ⟨335056,354294⟩ ⟨66183,69984⟩ "HIDIII" (by decide +kernel))))))))
private theorem c23328_19527 : Covers 19527 23328 := three 19527 23328 c69984_19527 c69984_42855 c69984_66183
private theorem c7776_3975 : Covers 3975 7776 := three 3975 7776 c23328_3975 c23328_11751 c23328_19527
-- row 6567 7776 DDDDIDIDIICOHOHOHODDIDDIDIICOHOHOOHHICOHOHHHHHHIDIII
private theorem c7776_6567 : Covers 6567 7776 := certified 6567 7776 3284 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨6567,7776⟩ ⟨3284,3888⟩ ⟨41515,49152⟩ "DDDDIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6567,7776⟩ ⟨41515,49152⟩ ⟨315260,373248⟩ "COHOHOHODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6567,7776⟩ ⟨315260,373248⟩ ⟨1120921,1327104⟩ "IDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6567,7776⟩ ⟨1120921,1327104⟩ ⟨709333,839808⟩ "OHOOHHICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6567,7776⟩ ⟨709333,839808⟩ ⟨14777,17496⟩ "OHHHHHHIDI" (by decide +kernel)) (
    block ⟨6567,7776⟩ ⟨14777,17496⟩ ⟨6567,7776⟩ "II" (by decide +kernel)))))))
private theorem c2592_1383 : Covers 1383 2592 := three 1383 2592 c7776_1383 c7776_3975 c7776_6567
theorem c1296_87 : Covers 87 1296 := two 87 1296 c2592_87 c2592_1383
-- row 411 23328 DDDDDIDIIICOHHHHHOOOHCOHHII
private theorem c23328_411 : Covers 411 23328 := certified 411 23328 274 15552 (by decide) (
    CollatzOneOddWords.append (block ⟨411,23328⟩ ⟨274,15552⟩ ⟨3463,196608⟩ "DDDDDIDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨411,23328⟩ ⟨3463,196608⟩ ⟨1646,93312⟩ "COHHHHHOOO" (by decide +kernel)) (
    block ⟨411,23328⟩ ⟨1646,93312⟩ ⟨411,23328⟩ "HCOHHII" (by decide +kernel))))
-- row 8187 23328 DDDIICOHCOHHOOHHICOHHII
private theorem c23328_8187 : Covers 8187 23328 := certified 8187 23328 4852 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨8187,23328⟩ ⟨4852,13824⟩ ⟨174668,497664⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨8187,23328⟩ ⟨174668,497664⟩ ⟨36844,104976⟩ "HHOOHHICOH" (by decide +kernel)) (
    block ⟨8187,23328⟩ ⟨36844,104976⟩ ⟨8187,23328⟩ "HII" (by decide +kernel))))
-- row 15963 69984 DDIDDDIDDDIICOHCOHHHHICOHHHHIDIDIIDDIDDDIDIDIIICOHHHHHHHOHOOOHCOHHII
private theorem c69984_15963 : Covers 15963 69984 := certified 15963 69984 13469 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨15963,69984⟩ ⟨13469,59049⟩ ⟨1532456,6718464⟩ "DDIDDDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15963,69984⟩ ⟨1532456,6718464⟩ ⟨862006,3779136⟩ "IICOHCOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15963,69984⟩ ⟨862006,3779136⟩ ⟨107750,472392⟩ "HICOHHHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15963,69984⟩ ⟨107750,472392⟩ ⟨1362152,5971968⟩ "IDIIDDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15963,69984⟩ ⟨1362152,5971968⟩ ⟨1614400,7077888⟩ "IDIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨15963,69984⟩ ⟨1614400,7077888⟩ ⟨42569,186624⟩ "HHHHHHOHOO" (by decide +kernel)) (
    block ⟨15963,69984⟩ ⟨42569,186624⟩ ⟨15963,69984⟩ "OHCOHHII" (by decide +kernel))))))))
-- row 39291 69984 COHOHOOOHCOHHII
private theorem c69984_39291 : Covers 39291 69984 := certified 39291 69984 27595 49152 (by decide) (
    CollatzOneOddWords.append (block ⟨39291,69984⟩ ⟨27595,49152⟩ ⟨235749,419904⟩ "COHOHOOOHC" (by decide +kernel)) (
    block ⟨39291,69984⟩ ⟨235749,419904⟩ ⟨39291,69984⟩ "OHHII" (by decide +kernel)))
-- row 62619 69984 DDDDDDDIICOHCOHHOOOOHHIDIIIIICOHHOOHHOHHHHI
private theorem c69984_62619 : Covers 62619 69984 := certified 62619 69984 49477 55296 (by decide) (
    CollatzOneOddWords.append (block ⟨62619,69984⟩ ⟨49477,55296⟩ ⟨8444073,9437184⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨62619,69984⟩ ⟨8444073,9437184⟩ ⟨36068732,40310784⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨62619,69984⟩ ⟨36068732,40310784⟩ ⟨4749789,5308416⟩ "HHIDIIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨62619,69984⟩ ⟨4749789,5308416⟩ ⟨375716,419904⟩ "OHHOOHHOHH" (by decide +kernel)) (
    block ⟨62619,69984⟩ ⟨375716,419904⟩ ⟨62619,69984⟩ "HHI" (by decide +kernel))))))
private theorem c23328_15963 : Covers 15963 23328 := three 15963 23328 c69984_15963 c69984_39291 c69984_62619
private theorem c7776_411 : Covers 411 7776 := three 411 7776 c23328_411 c23328_8187 c23328_15963
-- row 3003 23328 DDIDIICODDIDIICOHOHOOOHOHOHOHHHHIIDII
private theorem c23328_3003 : Covers 3003 23328 := certified 3003 23328 2003 15552 (by decide) (
    CollatzOneOddWords.append (block ⟨3003,23328⟩ ⟨2003,15552⟩ ⟨85448,663552⟩ "DDIDIICODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3003,23328⟩ ⟨85448,663552⟩ ⟨128171,995328⟩ "IDIICOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3003,23328⟩ ⟨128171,995328⟩ ⟨30416,236196⟩ "OOHOHOHOHH" (by decide +kernel)) (
    block ⟨3003,23328⟩ ⟨30416,236196⟩ ⟨3003,23328⟩ "HHIIDII" (by decide +kernel)))))
-- row 10779 69984 DDDIDIICOHOHCOHHOOHHICOHHII
private theorem c69984_10779 : Covers 10779 69984 := certified 10779 69984 6388 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨10779,69984⟩ ⟨6388,41472⟩ ⟨68137,442368⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10779,69984⟩ ⟨68137,442368⟩ ⟨32339,209952⟩ "OHCOHHOOHH" (by decide +kernel)) (
    block ⟨10779,69984⟩ ⟨32339,209952⟩ ⟨10779,69984⟩ "ICOHHII" (by decide +kernel))))
-- row 34107 69984 DDIDIICODDDDIIDDIICOHOOHOHHOOOHHHOHOHHHHIIDII
private theorem c69984_34107 : Covers 34107 69984 := certified 34107 69984 22739 46656 (by decide) (
    CollatzOneOddWords.append (block ⟨34107,69984⟩ ⟨22739,46656⟩ ⟨970184,1990656⟩ "DDIDIICODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34107,69984⟩ ⟨970184,1990656⟩ ⟨13798166,28311552⟩ "DDIIDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34107,69984⟩ ⟨13798166,28311552⟩ ⟨9823112,20155392⟩ "HOOHOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34107,69984⟩ ⟨9823112,20155392⟩ ⟨86336,177147⟩ "HHHOHOHHHH" (by decide +kernel)) (
    block ⟨34107,69984⟩ ⟨86336,177147⟩ ⟨34107,69984⟩ "IIDII" (by decide +kernel))))))
-- row 57435 69984 DDDDIIDIDIDDIIDIIICOHHHHOOHHOOHCOHHII
private theorem c69984_57435 : Covers 57435 69984 := certified 57435 69984 48461 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨57435,69984⟩ ⟨48461,59049⟩ ⟨612641,746496⟩ "DDDDIIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨57435,69984⟩ ⟨612641,746496⟩ ⟨2904368,3538944⟩ "DDIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨57435,69984⟩ ⟨2904368,3538944⟩ ⟨229742,279936⟩ "HHHHOOHHOO" (by decide +kernel)) (
    block ⟨57435,69984⟩ ⟨229742,279936⟩ ⟨57435,69984⟩ "HCOHHII" (by decide +kernel)))))
private theorem c23328_10779 : Covers 10779 23328 := three 10779 23328 c69984_10779 c69984_34107 c69984_57435
-- row 18555 23328 OOOHOOOHCOHHII
private theorem c23328_18555 : Covers 18555 23328 := certified 18555 23328 13031 16384 (by decide) (
    CollatzOneOddWords.append (block ⟨18555,23328⟩ ⟨13031,16384⟩ ⟨167000,209952⟩ "OOOHOOOHCO" (by decide +kernel)) (
    block ⟨18555,23328⟩ ⟨167000,209952⟩ ⟨18555,23328⟩ "HHII" (by decide +kernel)))
private theorem c7776_3003 : Covers 3003 7776 := three 3003 7776 c23328_3003 c23328_10779 c23328_18555
-- row 5595 7776 DDDIDIIDIDDDDDIICOHCOHHOOHHHOHOHHHHIIDII
private theorem c7776_5595 : Covers 5595 7776 := certified 5595 7776 3148 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨5595,7776⟩ ⟨3148,4374⟩ ⟨39794,55296⟩ "DDDIDIIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5595,7776⟩ ⟨39794,55296⟩ ⟨1910109,2654208⟩ "DDDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5595,7776⟩ ⟨1910109,2654208⟩ ⟨151093,209952⟩ "OHHOOHHHOH" (by decide +kernel)) (
    block ⟨5595,7776⟩ ⟨151093,209952⟩ ⟨5595,7776⟩ "OHHHHIIDII" (by decide +kernel)))))
theorem c2592_411 : Covers 411 2592 := three 411 2592 c7776_411 c7776_3003 c7776_5595
-- row 6375 23328 DDDDDIICOHODDIICOHCOHOHHHHHHHHI
private theorem c23328_6375 : Covers 6375 23328 := certified 6375 23328 3778 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨6375,23328⟩ ⟨3778,13824⟩ ⟨120895,442368⟩ "DDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6375,23328⟩ ⟨120895,442368⟩ ⟨3264170,11943936⟩ "ODDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6375,23328⟩ ⟨3264170,11943936⟩ ⟨9563,34992⟩ "HOHHHHHHHH" (by decide +kernel)) (
    block ⟨6375,23328⟩ ⟨9563,34992⟩ ⟨6375,23328⟩ "I" (by decide +kernel)))))
-- row 14151 69984 DDDDDIDDDIIDDIDIIIICOHHOHHHOHHOOHOHHI
private theorem c69984_14151 : Covers 14151 69984 := certified 14151 69984 7960 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨14151,69984⟩ ⟨7960,39366⟩ ⟨905669,4478976⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14151,69984⟩ ⟨905669,4478976⟩ ⟨1908237,9437184⟩ "IDDIDIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14151,69984⟩ ⟨1908237,9437184⟩ ⟨50315,248832⟩ "OHHOHHHOHH" (by decide +kernel)) (
    block ⟨14151,69984⟩ ⟨50315,248832⟩ ⟨14151,69984⟩ "OOHOHHI" (by decide +kernel)))))
-- row 37479 209952 DDDDDIDIDIDDIDDIDIIDIICOHOHHHHHOHOHHOOHOHHI
private theorem c209952_37479 : Covers 37479 209952 := certified 37479 209952 21082 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨37479,209952⟩ ⟨21082,118098⟩ ⟨799553,4478976⟩ "DDDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨37479,209952⟩ ⟨799553,4478976⟩ ⟨10107926,56623104⟩ "DDIDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨37479,209952⟩ ⟨10107926,56623104⟩ ⟨947618,5308416⟩ "IICOHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨37479,209952⟩ ⟨947618,5308416⟩ ⟨224876,1259712⟩ "HOHOHHOOHO" (by decide +kernel)) (
    block ⟨37479,209952⟩ ⟨224876,1259712⟩ ⟨37479,209952⟩ "HHI" (by decide +kernel))))))
-- row 107463 209952 DDDDDIDDDIIDDIDIIIIICOHHOOHHHOHHOOHOHHI
private theorem c209952_107463 : Covers 107463 209952 := certified 107463 209952 60448 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨107463,209952⟩ ⟨60448,118098⟩ ⟨6877637,13436928⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨107463,209952⟩ ⟨6877637,13436928⟩ ⟨3220255,6291456⟩ "IDDIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨107463,209952⟩ ⟨3220255,6291456⟩ ⟨1528364,2985984⟩ "COHHOOHHHO" (by decide +kernel)) (
    block ⟨107463,209952⟩ ⟨1528364,2985984⟩ ⟨107463,209952⟩ "HHOOHOHHI" (by decide +kernel)))))
-- row 177447 209952 CODDIDIICOHOHOOOHHHOOHHICOHHII
private theorem c209952_177447 : Covers 177447 209952 := certified 177447 209952 124627 147456 (by decide) (
    CollatzOneOddWords.append (block ⟨177447,209952⟩ ⟨124627,147456⟩ ⟨5982098,7077888⟩ "CODDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨177447,209952⟩ ⟨5982098,7077888⟩ ⟨1419581,1679616⟩ "HOHOOOHHHO" (by decide +kernel)) (
    block ⟨177447,209952⟩ ⟨1419581,1679616⟩ ⟨177447,209952⟩ "OHHICOHHII" (by decide +kernel))))
private theorem c69984_37479 : Covers 37479 69984 := three 37479 69984 c209952_37479 c209952_107463 c209952_177447
-- row 60807 69984 DDDIDIICOHOHOOOOHHHHI
private theorem c69984_60807 : Covers 60807 69984 := certified 60807 69984 36034 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨60807,69984⟩ ⟨36034,41472⟩ ⟨384361,442368⟩ "DDDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨60807,69984⟩ ⟨384361,442368⟩ ⟨91211,104976⟩ "OHOOOOHHHH" (by decide +kernel)) (
    block ⟨60807,69984⟩ ⟨91211,104976⟩ ⟨60807,69984⟩ "I" (by decide +kernel))))
private theorem c23328_14151 : Covers 14151 23328 := three 14151 23328 c69984_14151 c69984_37479 c69984_60807
-- row 21927 23328 DDDDDIDDDIIDDIDIIICOHHHHHOHHOOHOHHI
private theorem c23328_21927 : Covers 21927 23328 := certified 21927 23328 12334 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨21927,23328⟩ ⟨12334,13122⟩ ⟨1403333,1492992⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨21927,23328⟩ ⟨1403333,1492992⟩ ⟨6652832,7077888⟩ "IDDIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨21927,23328⟩ ⟨6652832,7077888⟩ ⟨175418,186624⟩ "HHHHHOHHOO" (by decide +kernel)) (
    block ⟨21927,23328⟩ ⟨175418,186624⟩ ⟨21927,23328⟩ "HOHHI" (by decide +kernel)))))
theorem c7776_6375 : Covers 6375 7776 := three 6375 7776 c23328_6375 c23328_14151 c23328_21927
-- row 1659 6912 DIDIIDII
private theorem c6912_1659 : Covers 1659 6912 := certified 1659 6912 1576 6561 (by decide) (
    block ⟨1659,6912⟩ ⟨1576,6561⟩ ⟨1659,6912⟩ "DIDIIDII" (by decide +kernel))
-- row 5115 13824 DDIDDDIDIICOHOHCOHHHHICOHHIDDIDDDIIDIDIIIICOHHOHHHHI
private theorem c13824_5115 : Covers 5115 13824 := certified 5115 13824 4856 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨5115,13824⟩ ⟨4856,13122⟩ ⟨61387,165888⟩ "DDIDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5115,13824⟩ ⟨61387,165888⟩ ⟨58270,157464⟩ "COHOHCOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5115,13824⟩ ⟨58270,157464⟩ ⟨38845,104976⟩ "HICOHHIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5115,13824⟩ ⟨38845,104976⟩ ⟨163691,442368⟩ "DDDIIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5115,13824⟩ ⟨163691,442368⟩ ⟨15346,41472⟩ "IICOHHOHHH" (by decide +kernel)) (
    block ⟨5115,13824⟩ ⟨15346,41472⟩ ⟨5115,13824⟩ "HI" (by decide +kernel)))))))
-- row 12027 13824 ODDDDDDIIDDIDIIIICOHHOHHHOHHOOHHIDIIDII
private theorem c13824_12027 : Covers 12027 13824 := certified 12027 13824 11417 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨12027,13824⟩ ⟨11417,13122⟩ ⟨974278,1119744⟩ "ODDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12027,13824⟩ ⟨974278,1119744⟩ ⟨1154698,1327104⟩ "DIDIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12027,13824⟩ ⟨1154698,1327104⟩ ⟨91340,104976⟩ "HOHHHOHHOO" (by decide +kernel)) (
    block ⟨12027,13824⟩ ⟨91340,104976⟩ ⟨12027,13824⟩ "HHIDIIDII" (by decide +kernel)))))
private theorem c6912_5115 : Covers 5115 6912 := two 5115 6912 c13824_5115 c13824_12027
private theorem c3456_1659 : Covers 1659 3456 := two 1659 3456 c6912_1659 c6912_5115
-- row 3387 3456 DDIIDII
private theorem c3456_3387 : Covers 3387 3456 := certified 3387 3456 2144 2187 (by decide) (
    block ⟨3387,3456⟩ ⟨2144,2187⟩ ⟨3387,3456⟩ "DDIIDII" (by decide +kernel))
theorem c1728_1659 : Covers 1659 1728 := two 1659 1728 c3456_1659 c3456_3387
-- row 1455 6912 DDIDIIII
private theorem c6912_1455 : Covers 1455 6912 := certified 1455 6912 1382 6561 (by decide) (
    block ⟨1455,6912⟩ ⟨1382,6561⟩ ⟨1455,6912⟩ "DDIDIIII" (by decide +kernel))
-- row 4911 6912 DIDDDIDIDIDIDDDDIICOHOOOOHHHHOHHHHOHHIDIDIIII
private theorem c6912_4911 : Covers 4911 6912 := certified 4911 6912 4663 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨4911,6912⟩ ⟨4663,6561⟩ ⟨58945,82944⟩ "DIDDDIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4911,6912⟩ ⟨58945,82944⟩ ⟨2514974,3538944⟩ "DIDDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4911,6912⟩ ⟨2514974,3538944⟩ ⟨596816,839808⟩ "HOOOOHHHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4911,6912⟩ ⟨596816,839808⟩ ⟨12433,17496⟩ "HHHHOHHIDI" (by decide +kernel)) (
    block ⟨4911,6912⟩ ⟨12433,17496⟩ ⟨4911,6912⟩ "DIIII" (by decide +kernel))))))
theorem c3456_1455 : Covers 1455 3456 := two 1455 3456 c6912_1455 c6912_4911
-- row 879 3888 DDDDIDIICODDIDIICOHOHOOOHOHCOHHOHHIDIIDIICOHOHHHHIIII
theorem c3888_879 : Covers 879 3888 := certified 879 3888 440 1944 (by decide) (
    CollatzOneOddWords.append (block ⟨879,3888⟩ ⟨440,1944⟩ ⟨18770,82944⟩ "DDDDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨879,3888⟩ ⟨18770,82944⟩ ⟨150158,663552⟩ "DDIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨879,3888⟩ ⟨150158,663552⟩ ⟨213802,944784⟩ "HOOOHOHCOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨879,3888⟩ ⟨213802,944784⟩ ⟨31673,139968⟩ "HOHHIDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨879,3888⟩ ⟨31673,139968⟩ ⟨2969,13122⟩ "ICOHOHHHHI" (by decide +kernel)) (
    block ⟨879,3888⟩ ⟨2969,13122⟩ ⟨879,3888⟩ "III" (by decide +kernel)))))))
-- row 951 1296 OOOOHCOHHII
theorem c1296_951 : Covers 951 1296 := certified 951 1296 751 1024 (by decide) (
    CollatzOneOddWords.append (block ⟨951,1296⟩ ⟨751,1024⟩ ⟨1427,1944⟩ "OOOOHCOHHI" (by decide +kernel)) (
    block ⟨951,1296⟩ ⟨1427,1944⟩ ⟨951,1296⟩ "I" (by decide +kernel)))
-- row 759 864 DDIII
theorem c864_759 : Covers 759 864 := certified 759 864 641 729 (by decide) (
    block ⟨759,864⟩ ⟨641,729⟩ ⟨759,864⟩ "DDIII" (by decide +kernel))
end CollatzOneOddTable
