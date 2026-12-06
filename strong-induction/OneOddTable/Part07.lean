import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 135 1296 DDIDDDIICOHCOHHHHICOHHII
private theorem c1296_135 : Covers 135 1296 := certified 135 1296 68 648 (by decide) (
    CollatzOneOddWords.append (block ⟨135,1296⟩ ⟨68,648⟩ ⟨2894,27648⟩ "DDIDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨135,1296⟩ ⟨2894,27648⟩ ⟨1220,11664⟩ "HCOHHHHICO" (by decide +kernel)) (
    block ⟨135,1296⟩ ⟨1220,11664⟩ ⟨135,1296⟩ "HHII" (by decide +kernel))))
-- row 567 1296 DDDDDDDIDDIDIIICOHHHHHOHOHODDIDDIDIIICOHHHHHOHOHHI
private theorem c1296_567 : Covers 567 1296 := certified 567 1296 319 729 (by decide) (
    CollatzOneOddWords.append (block ⟨567,1296⟩ ⟨319,729⟩ ⟨108884,248832⟩ "DDDDDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨567,1296⟩ ⟨108884,248832⟩ ⟨24196,55296⟩ "IDIIICOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨567,1296⟩ ⟨24196,55296⟩ ⟨13613,31104⟩ "HHOHOHODDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨567,1296⟩ ⟨13613,31104⟩ ⟨48400,110592⟩ "DDIDIIICOH" (by decide +kernel)) (
    block ⟨567,1296⟩ ⟨48400,110592⟩ ⟨567,1296⟩ "HHHHOHOHHI" (by decide +kernel))))))
-- row 999 3888 DDIDIDIICOHOHOHCOHHII
private theorem c3888_999 : Covers 999 3888 := certified 999 3888 500 1944 (by decide) (
    CollatzOneOddWords.append (block ⟨999,3888⟩ ⟨500,1944⟩ ⟨7106,27648⟩ "DDIDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨999,3888⟩ ⟨7106,27648⟩ ⟨1499,5832⟩ "HOHOHCOHHI" (by decide +kernel)) (
    block ⟨999,3888⟩ ⟨1499,5832⟩ ⟨999,3888⟩ "I" (by decide +kernel))))
-- row 2295 34992 DDIDDDIIIDDDIICOHOOOHHOOHOHHHHII
private theorem c34992_2295 : Covers 2295 34992 := certified 2295 34992 1148 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨2295,34992⟩ ⟨1148,17496⟩ ⟨14510,221184⟩ "DDIDDDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2295,34992⟩ ⟨14510,221184⟩ ⟨195884,2985984⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2295,34992⟩ ⟨195884,2985984⟩ ⟨5165,78732⟩ "HHOOHOHHHH" (by decide +kernel)) (
    block ⟨2295,34992⟩ ⟨5165,78732⟩ ⟨2295,34992⟩ "II" (by decide +kernel)))))
-- row 13959 34992 DDIDDDIDDDDIDIDIICOHOHOHOOOOHHOHHHHHHIII
private theorem c34992_13959 : Covers 13959 34992 := certified 13959 34992 6980 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨13959,34992⟩ ⟨6980,17496⟩ ⟨794152,1990656⟩ "DDIDDDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13959,34992⟩ ⟨794152,1990656⟩ ⟨2823649,7077888⟩ "DIDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13959,34992⟩ ⟨2823649,7077888⟩ ⟨2010197,5038848⟩ "OHOHOOOOHH" (by decide +kernel)) (
    block ⟨13959,34992⟩ ⟨2010197,5038848⟩ ⟨13959,34992⟩ "OHHHHHHIII" (by decide +kernel)))))
-- row 25623 34992 DDIDIDIDDIDDDIICOHCOHHHHOHHHOHCOHHII
private theorem c34992_25623 : Covers 25623 34992 := certified 25623 34992 12812 17496 (by decide) (
    CollatzOneOddWords.append (block ⟨25623,34992⟩ ⟨12812,17496⟩ ⟨161965,221184⟩ "DDIDIDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25623,34992⟩ ⟨161965,221184⟩ ⟨5830736,7962624⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨25623,34992⟩ ⟨5830736,7962624⟩ ⟨51247,69984⟩ "HHHHOHHHOH" (by decide +kernel)) (
    block ⟨25623,34992⟩ ⟨51247,69984⟩ ⟨25623,34992⟩ "COHHII" (by decide +kernel)))))
private theorem c11664_2295 : Covers 2295 11664 := three 2295 11664 c34992_2295 c34992_13959 c34992_25623
-- row 6183 11664 DDIDIDDDDDIDIICOHOHCOHHOOHHHHHHII
private theorem c11664_6183 : Covers 6183 11664 := certified 6183 11664 3092 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨6183,11664⟩ ⟨3092,5832⟩ ⟨351776,663552⟩ "DDIDIDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6183,11664⟩ ⟨351776,663552⟩ ⟨1055325,1990656⟩ "IDIICOHOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6183,11664⟩ ⟨1055325,1990656⟩ ⟨27826,52488⟩ "OHHOOHHHHH" (by decide +kernel)) (
    block ⟨6183,11664⟩ ⟨27826,52488⟩ ⟨6183,11664⟩ "HII" (by decide +kernel)))))
-- row 10071 11664 DDIDDDIIDDIICOHOOHOHHOHHICOHHII
private theorem c11664_10071 : Covers 10071 11664 := certified 10071 11664 5036 5832 (by decide) (
    CollatzOneOddWords.append (block ⟨10071,11664⟩ ⟨5036,5832⟩ ⟨190988,221184⟩ "DDIDDDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10071,11664⟩ ⟨190988,221184⟩ ⟨161146,186624⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10071,11664⟩ ⟨161146,186624⟩ ⟨15107,17496⟩ "HOHHICOHHI" (by decide +kernel)) (
    block ⟨10071,11664⟩ ⟨15107,17496⟩ ⟨10071,11664⟩ "I" (by decide +kernel)))))
private theorem c3888_2295 : Covers 2295 3888 := three 2295 3888 c11664_2295 c11664_6183 c11664_10071
-- row 3591 23328 DDDDIDDIDIDDDIICOHOOOHOHHHCOHOHHHHHHIDIII
private theorem c23328_3591 : Covers 3591 23328 := certified 3591 23328 1796 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨3591,23328⟩ ⟨1796,11664⟩ ⟨68113,442368⟩ "DDDDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3591,23328⟩ ⟨68113,442368⟩ ⟨1226033,7962624⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3591,23328⟩ ⟨1226033,7962624⟩ ⟨581888,3779136⟩ "OHOHHHCOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3591,23328⟩ ⟨581888,3779136⟩ ⟨5387,34992⟩ "HHHHHHIDII" (by decide +kernel)) (
    block ⟨3591,23328⟩ ⟨5387,34992⟩ ⟨3591,23328⟩ "I" (by decide +kernel))))))
-- row 11367 209952 DDDDIDDIDIDIDIDIICOHOHOHOHOHCOHCOHOHHHHHHIDIII
private theorem c209952_11367 : Covers 11367 209952 := certified 11367 209952 5684 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨11367,209952⟩ ⟨5684,104976⟩ ⟨215569,3981312⟩ "DDDDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11367,209952⟩ ⟨215569,3981312⟩ ⟨766465,14155776⟩ "DIDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11367,209952⟩ ⟨766465,14155776⟩ ⟨1091318,20155392⟩ "OHOHOHOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨11367,209952⟩ ⟨1091318,20155392⟩ ⟨57550,1062882⟩ "HCOHOHHHHH" (by decide +kernel)) (
    block ⟨11367,209952⟩ ⟨57550,1062882⟩ ⟨11367,209952⟩ "HIDIII" (by decide +kernel))))))
-- row 81351 209952 DDIDDDIIIIDDIICOHOOHCOHCOHHHHHHI
private theorem c209952_81351 : Covers 81351 209952 := certified 81351 209952 40676 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨81351,209952⟩ ⟨40676,104976⟩ ⟨171407,442368⟩ "DDIDDDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨81351,209952⟩ ⟨171407,442368⟩ ⟨771331,1990656⟩ "DDIICOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨81351,209952⟩ ⟨771331,1990656⟩ ⟨244054,629856⟩ "COHCOHHHHH" (by decide +kernel)) (
    block ⟨81351,209952⟩ ⟨244054,629856⟩ ⟨81351,209952⟩ "HI" (by decide +kernel)))))
-- row 151335 209952 OODDDDIDIICOHOHCOHHOHHHOHOHHI
private theorem c209952_151335 : Covers 151335 209952 := certified 151335 209952 106287 147456 (by decide) (
    CollatzOneOddWords.append (block ⟨151335,209952⟩ ⟨106287,147456⟩ ⟨2267467,3145728⟩ "OODDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨151335,209952⟩ ⟨2267467,3145728⟩ ⟨6456968,8957952⟩ "COHOHCOHHO" (by decide +kernel)) (
    block ⟨151335,209952⟩ ⟨6456968,8957952⟩ ⟨151335,209952⟩ "HHHOHOHHI" (by decide +kernel))))
private theorem c69984_11367 : Covers 11367 69984 := three 11367 69984 c209952_11367 c209952_81351 c209952_151335
-- row 34695 69984 DDDDIDDIDIDIDDDIICOHOOOHOHHOHOHHHHOOOHODDIIIIIDDIICOHCOHOHHHHHHIDIII
private theorem c69984_34695 : Covers 34695 69984 := certified 34695 69984 17348 34992 (by decide) (
    CollatzOneOddWords.append (block ⟨34695,69984⟩ ⟨17348,34992⟩ ⟨657937,1327104⟩ "DDDDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34695,69984⟩ ⟨657937,1327104⟩ ⟨7017991,14155776⟩ "DIDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34695,69984⟩ ⟨7017991,14155776⟩ ⟨4996208,10077696⟩ "OOOHOHHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34695,69984⟩ ⟨4996208,10077696⟩ ⟨1580836,3188646⟩ "HHHHOOOHOD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34695,69984⟩ ⟨1580836,3188646⟩ ⟨740179,1492992⟩ "DIIIIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨34695,69984⟩ ⟨740179,1492992⟩ ⟨702592,1417176⟩ "COHCOHOHHH" (by decide +kernel)) (
    block ⟨34695,69984⟩ ⟨702592,1417176⟩ ⟨34695,69984⟩ "HHHIDIII" (by decide +kernel))))))))
-- row 58023 69984 OODDDDDDIICOHCOHHOOOHHIDIIIICOHHOHHHOHOHHI
private theorem c69984_58023 : Covers 58023 69984 := certified 58023 69984 40751 49152 (by decide) (
    CollatzOneOddWords.append (block ⟨58023,69984⟩ ⟨40751,49152⟩ ⟨2608099,3145728⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨58023,69984⟩ ⟨2608099,3145728⟩ ⟨22280912,26873856⟩ "COHCOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨58023,69984⟩ ⟨22280912,26873856⟩ ⟨6601748,7962624⟩ "HHIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨58023,69984⟩ ⟨6601748,7962624⟩ ⟨174070,209952⟩ "HHOHHHOHOH" (by decide +kernel)) (
    block ⟨58023,69984⟩ ⟨174070,209952⟩ ⟨58023,69984⟩ "HI" (by decide +kernel))))))
private theorem c23328_11367 : Covers 11367 23328 := three 11367 23328 c69984_11367 c69984_34695 c69984_58023
-- row 19143 23328 DDDDDDDDIDIIICOHHHHIDDDIICOHOOOHOHCOHOHHHHOHODDIIIIIDDIICOHCOHOHHHHHHIDIII
private theorem c23328_19143 : Covers 19143 23328 := certified 19143 23328 9572 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨19143,23328⟩ ⟨9572,11664⟩ ⟨3267242,3981312⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19143,23328⟩ ⟨3267242,3981312⟩ ⟨181513,221184⟩ "IIICOHHHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19143,23328⟩ ⟨181513,221184⟩ ⟨3267233,3981312⟩ "DDDIICOHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19143,23328⟩ ⟨3267233,3981312⟩ ⟨1550660,1889568⟩ "OHOHCOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19143,23328⟩ ⟨1550660,1889568⟩ ⟨516887,629856⟩ "HHOHODDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19143,23328⟩ ⟨516887,629856⟩ ⟨2756721,3359232⟩ "IIDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨19143,23328⟩ ⟨2756721,3359232⟩ ⟨32305,39366⟩ "OHOHHHHHHI" (by decide +kernel)) (
    block ⟨19143,23328⟩ ⟨32305,39366⟩ ⟨19143,23328⟩ "DIII" (by decide +kernel)))))))))
private theorem c7776_3591 : Covers 3591 7776 := three 3591 7776 c23328_3591 c23328_11367 c23328_19143
-- row 7479 7776 DDIII
private theorem c7776_7479 : Covers 7479 7776 := certified 7479 7776 6311 6561 (by decide) (
    block ⟨7479,7776⟩ ⟨6311,6561⟩ ⟨7479,7776⟩ "DDIII" (by decide +kernel))
private theorem c3888_3591 : Covers 3591 3888 := two 3591 3888 c7776_3591 c7776_7479
private theorem c1296_999 : Covers 999 1296 := three 999 1296 c3888_999 c3888_2295 c3888_3591
theorem c432_135 : Covers 135 432 := three 135 432 c1296_135 c1296_567 c1296_999
-- row 5499 23328 DDDIICOHOOOHHHCOHHII
private theorem c23328_5499 : Covers 5499 23328 := certified 5499 23328 3259 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨5499,23328⟩ ⟨3259,13824⟩ ⟨58661,248832⟩ "DDDIICOHOO" (by decide +kernel)) (
    block ⟨5499,23328⟩ ⟨58661,248832⟩ ⟨5499,23328⟩ "OHHHCOHHII" (by decide +kernel)))
-- row 13275 139968 ODDDDIDIDDIICODDIDIIIDIIIICOHHOHHOHOHOHHOHHICOHHII
private theorem c139968_13275 : Covers 13275 139968 := certified 13275 139968 11201 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨13275,139968⟩ ⟨11201,118098⟩ ⟨955844,10077696⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13275,139968⟩ ⟨955844,10077696⟩ ⟨4531403,47775744⟩ "IICODDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13275,139968⟩ ⟨4531403,47775744⟩ ⟨1342637,14155776⟩ "IDIIIICOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13275,139968⟩ ⟨1342637,14155776⟩ ⟨106205,1119744⟩ "OHHOHOHOHH" (by decide +kernel)) (
    block ⟨13275,139968⟩ ⟨106205,1119744⟩ ⟨13275,139968⟩ "OHHICOHHII" (by decide +kernel))))))
-- row 59931 419904 DDDIIDDDDIICOHCOHHOHHHHOHOHCOHHII
private theorem c419904_59931 : Covers 59931 419904 := certified 59931 419904 35515 248832 (by decide) (
    CollatzOneOddWords.append (block ⟨59931,419904⟩ ⟨35515,248832⟩ ⟨1346933,9437184⟩ "DDDIIDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨59931,419904⟩ ⟨1346933,9437184⟩ ⟨1704712,11943936⟩ "ICOHCOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨59931,419904⟩ ⟨1704712,11943936⟩ ⟨269692,1889568⟩ "HHHOHOHCOH" (by decide +kernel)) (
    block ⟨59931,419904⟩ ⟨269692,1889568⟩ ⟨59931,419904⟩ "HII" (by decide +kernel)))))
-- row 199899 419904 ODDDDIDIDDIICODDIDIIIDIIIIICOHHOOHHOHOHOHHOHHICOHHII
private theorem c419904_199899 : Covers 199899 419904 := certified 199899 419904 168665 354294 (by decide) (
    CollatzOneOddWords.append (block ⟨199899,419904⟩ ⟨168665,354294⟩ ⟨14392772,30233088⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨199899,419904⟩ ⟨14392772,30233088⟩ ⟨68232395,143327232⟩ "IICODDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨199899,419904⟩ ⟨68232395,143327232⟩ ⟨26956006,56623104⟩ "IDIIIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨199899,419904⟩ ⟨26956006,56623104⟩ ⟨6396788,13436928⟩ "HOOHHOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨199899,419904⟩ ⟨6396788,13436928⟩ ⟨449774,944784⟩ "HHOHHICOHH" (by decide +kernel)) (
    block ⟨199899,419904⟩ ⟨449774,944784⟩ ⟨199899,419904⟩ "II" (by decide +kernel)))))))
-- row 339867 419904 CODDIDIIIDDIICOHOOHOOOOOHHHHHHII
private theorem c419904_339867 : Covers 339867 419904 := certified 339867 419904 201403 248832 (by decide) (
    CollatzOneOddWords.append (block ⟨339867,419904⟩ ⟨201403,248832⟩ ⟨2864398,3538944⟩ "CODDIDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨339867,419904⟩ ⟨2864398,3538944⟩ ⟨9667343,11943936⟩ "DIICOHOOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨339867,419904⟩ ⟨9667343,11943936⟩ ⟨764702,944784⟩ "OOOOHHHHHH" (by decide +kernel)) (
    block ⟨339867,419904⟩ ⟨764702,944784⟩ ⟨339867,419904⟩ "II" (by decide +kernel)))))
private theorem c139968_59931 : Covers 59931 139968 := three 59931 139968 c419904_59931 c419904_199899 c419904_339867
-- row 106587 139968 DDDDDIIIDIIDDIDDDDIICOHOOOOHHOOHOHOHHHOHHHHIIIDII
private theorem c139968_106587 : Covers 106587 139968 := certified 106587 139968 59956 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨106587,139968⟩ ⟨59956,78732⟩ ⟨757961,995328⟩ "DDDDDIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨106587,139968⟩ ⟨757961,995328⟩ ⟨9582115,12582912⟩ "IDDIDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨106587,139968⟩ ⟨9582115,12582912⟩ ⟨40929857,53747712⟩ "COHOOOOHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨106587,139968⟩ ⟨40929857,53747712⟩ ⟨3237616,4251528⟩ "OHOHOHHHOH" (by decide +kernel)) (
    block ⟨106587,139968⟩ ⟨3237616,4251528⟩ ⟨106587,139968⟩ "HHHIIIDII" (by decide +kernel))))))
private theorem c46656_13275 : Covers 13275 46656 := three 13275 46656 c139968_13275 c139968_59931 c139968_106587
-- row 36603 93312 DDDIDIDDDDIICOHOOOOHHHHHHOHHIDIIDII
private theorem c93312_36603 : Covers 36603 93312 := certified 36603 93312 20590 52488 (by decide) (
    CollatzOneOddWords.append (block ⟨36603,93312⟩ ⟨20590,52488⟩ ⟨2342672,5971968⟩ "DDDIDIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨36603,93312⟩ ⟨2342672,5971968⟩ ⟨5929888,15116544⟩ "IICOHOOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨36603,93312⟩ ⟨5929888,15116544⟩ ⟨92654,236196⟩ "HHHHHOHHID" (by decide +kernel)) (
    block ⟨36603,93312⟩ ⟨92654,236196⟩ ⟨36603,93312⟩ "IIDII" (by decide +kernel)))))
-- row 83259 93312 DDIIDII
private theorem c93312_83259 : Covers 83259 93312 := certified 83259 93312 52688 59049 (by decide) (
    block ⟨83259,93312⟩ ⟨52688,59049⟩ ⟨83259,93312⟩ "DDIIDII" (by decide +kernel))
private theorem c46656_36603 : Covers 36603 46656 := two 36603 46656 c93312_36603 c93312_83259
private theorem c23328_13275 : Covers 13275 23328 := two 13275 23328 c46656_13275 c46656_36603
-- row 21051 69984 CODDIDIIDDIICOHOOHOHOHHOHHICOHHII
private theorem c69984_21051 : Covers 21051 69984 := certified 21051 69984 12475 41472 (by decide) (
    CollatzOneOddWords.append (block ⟨21051,69984⟩ ⟨12475,41472⟩ ⟨532268,1769472⟩ "CODDIDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨21051,69984⟩ ⟨532268,1769472⟩ ⟨449101,1492992⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨21051,69984⟩ ⟨449101,1492992⟩ ⟨94732,314928⟩ "OHHOHHICOH" (by decide +kernel)) (
    block ⟨21051,69984⟩ ⟨94732,314928⟩ ⟨21051,69984⟩ "HII" (by decide +kernel)))))
-- row 44379 69984 DDDIDIDDDDIICOHOOOOHHHHHHIDDIDIDIIDDDDIICOHOOOOHOHHOHHIDIDIDIDDDIDIIIIIICOHHOOOHHHOOHOHOHOHHHHIIDII
private theorem c69984_44379 : Covers 44379 69984 := certified 44379 69984 24964 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨24964,39366⟩ ⟨2840336,4478976⟩ "DDDIDIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨2840336,4478976⟩ ⟨7189600,11337408⟩ "IICOHOOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨7189600,11337408⟩ ⟨798842,1259712⟩ "HHHHHIDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨798842,1259712⟩ ⟨3366307,5308416⟩ "IDIIDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨3366307,5308416⟩ ⟨14379130,22674816⟩ "COHOOOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨14379130,22674816⟩ ⟨6390722,10077696⟩ "HOHHIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨6390722,10077696⟩ ⟨8976815,14155776⟩ "IDDDIDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨8976815,14155776⟩ ⟨7574188,11943936⟩ "IICOHHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨44379,69984⟩ ⟨7574188,11943936⟩ ⟨1797392,2834352⟩ "HHOOHOHOHO" (by decide +kernel)) (
    block ⟨44379,69984⟩ ⟨1797392,2834352⟩ ⟨44379,69984⟩ "HHHHIIDII" (by decide +kernel)))))))))))
-- row 67707 209952 DDDDDIICOHOOOOOHOHOHHHHOHHIDII
private theorem c209952_67707 : Covers 67707 209952 := certified 67707 209952 35665 110592 (by decide) (
    CollatzOneOddWords.append (block ⟨67707,209952⟩ ⟨35665,110592⟩ ⟨1141279,3538944⟩ "DDDDDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨67707,209952⟩ ⟨1141279,3538944⟩ ⟨2437480,7558272⟩ "OOOOOHOHOH" (by decide +kernel)) (
    block ⟨67707,209952⟩ ⟨2437480,7558272⟩ ⟨67707,209952⟩ "HHHOHHIDII" (by decide +kernel))))
-- row 137691 209952 CODDIDIDDDDIDIDIICOHOHOHOOOOHHHHHHHHICOHHII
private theorem c209952_137691 : Covers 137691 209952 := certified 137691 209952 81595 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨137691,209952⟩ ⟨81595,124416⟩ ⟨10444168,15925248⟩ "CODDIDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨137691,209952⟩ ⟨10444168,15925248⟩ ⟨37134817,56623104⟩ "DIDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨137691,209952⟩ ⟨37134817,56623104⟩ ⟨26436800,40310784⟩ "OHOHOOOOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨137691,209952⟩ ⟨26436800,40310784⟩ ⟨619612,944784⟩ "HHHHHHICOH" (by decide +kernel)) (
    block ⟨137691,209952⟩ ⟨619612,944784⟩ ⟨137691,209952⟩ "HII" (by decide +kernel))))))
-- row 207675 209952 CODDIDIIIDDDIICOHOOOHHOOOOHHHHHHII
private theorem c209952_207675 : Covers 207675 209952 := certified 207675 209952 123067 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨207675,209952⟩ ⟨123067,124416⟩ ⟨1750286,1769472⟩ "CODDIDIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨207675,209952⟩ ⟨1750286,1769472⟩ ⟨23628860,23887872⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨207675,209952⟩ ⟨23628860,23887872⟩ ⟨1869080,1889568⟩ "HHOOOOHHHH" (by decide +kernel)) (
    block ⟨207675,209952⟩ ⟨1869080,1889568⟩ ⟨207675,209952⟩ "HHII" (by decide +kernel)))))
private theorem c69984_67707 : Covers 67707 69984 := three 67707 69984 c209952_67707 c209952_137691 c209952_207675
private theorem c23328_21051 : Covers 21051 23328 := three 21051 23328 c69984_21051 c69984_44379 c69984_67707
theorem c7776_5499 : Covers 5499 7776 := three 5499 7776 c23328_5499 c23328_13275 c23328_21051
-- row 219 15552 ODDDDIDIIDDDIDIIIICOHHOHHHOOHHICOHHII
private theorem c15552_219 : Covers 219 15552 := certified 219 15552 185 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨219,15552⟩ ⟨185,13122⟩ ⟨5270,373248⟩ "ODDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨219,15552⟩ ⟨5270,373248⟩ ⟨24980,1769472⟩ "DDIDIIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨219,15552⟩ ⟨24980,1769472⟩ ⟨659,46656⟩ "HHOHHHOOHH" (by decide +kernel)) (
    block ⟨219,15552⟩ ⟨659,46656⟩ ⟨219,15552⟩ "ICOHHII" (by decide +kernel)))))
-- row 5403 15552 DDIICOHOOOHOHOODDDDIDIDIIIDIDIIICOHHHHHHOOHOHHI
private theorem c15552_5403 : Covers 5403 15552 := certified 5403 15552 3602 10368 (by decide) (
    CollatzOneOddWords.append (block ⟨5403,15552⟩ ⟨3602,10368⟩ ⟨48626,139968⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5403,15552⟩ ⟨48626,139968⟩ ⟨437653,1259712⟩ "HOHOODDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5403,15552⟩ ⟨437653,1259712⟩ ⟨614753,1769472⟩ "DIDIIIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5403,15552⟩ ⟨614753,1769472⟩ ⟨19211,55296⟩ "IICOHHHHHH" (by decide +kernel)) (
    block ⟨5403,15552⟩ ⟨19211,55296⟩ ⟨5403,15552⟩ "OOHOHHI" (by decide +kernel))))))
-- row 10587 46656 DDIICOHOOOHOHOODDDDIDIDIIIDIDIIIICOHHOHHHHOOHOHHI
private theorem c46656_10587 : Covers 10587 46656 := certified 10587 46656 7058 31104 (by decide) (
    CollatzOneOddWords.append (block ⟨10587,46656⟩ ⟨7058,31104⟩ ⟨95282,419904⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10587,46656⟩ ⟨95282,419904⟩ ⟨857557,3779136⟩ "HOHOODDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10587,46656⟩ ⟨857557,3779136⟩ ⟨1204577,5308416⟩ "DIDIIIDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨10587,46656⟩ ⟨1204577,5308416⟩ ⟨150572,663552⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨10587,46656⟩ ⟨150572,663552⟩ ⟨10587,46656⟩ "HHOOHOHHI" (by decide +kernel))))))
-- row 26139 46656 DDDIICOHOOOOHHHHI
private theorem c46656_26139 : Covers 26139 46656 := certified 26139 46656 15490 27648 (by decide) (
    CollatzOneOddWords.append (block ⟨26139,46656⟩ ⟨15490,27648⟩ ⟨278819,497664⟩ "DDDIICOHOO" (by decide +kernel)) (
    block ⟨26139,46656⟩ ⟨278819,497664⟩ ⟨26139,46656⟩ "OOHHHHI" (by decide +kernel)))
-- row 41691 46656 ODDDDIDIIDDDIDIIIIICOHHOOHHHOOHHICOHHII
private theorem c46656_41691 : Covers 41691 46656 := certified 41691 46656 35177 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨41691,46656⟩ ⟨35177,39366⟩ ⟨1000598,1119744⟩ "ODDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨41691,46656⟩ ⟨1000598,1119744⟩ ⟨2108253,2359296⟩ "DDIDIIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨41691,46656⟩ ⟨2108253,2359296⟩ ⟨500300,559872⟩ "OHHOOHHHOO" (by decide +kernel)) (
    block ⟨41691,46656⟩ ⟨500300,559872⟩ ⟨41691,46656⟩ "HHICOHHII" (by decide +kernel)))))
private theorem c15552_10587 : Covers 10587 15552 := three 10587 15552 c46656_10587 c46656_26139 c46656_41691
private theorem c5184_219 : Covers 219 5184 := three 219 5184 c15552_219 c15552_5403 c15552_10587
-- row 1947 15552 ODDDDDDIIDDDDIIDIIIICOHHOHHICOHHHHOHHICOHHII
private theorem c15552_1947 : Covers 1947 15552 := certified 1947 15552 1643 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨1947,15552⟩ ⟨1643,13122⟩ ⟨140230,1119744⟩ "ODDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1947,15552⟩ ⟨140230,1119744⟩ ⟨196975,1572864⟩ "DDDIIDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1947,15552⟩ ⟨196975,1572864⟩ ⟨249296,1990656⟩ "COHHOHHICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1947,15552⟩ ⟨249296,1990656⟩ ⟨17528,139968⟩ "HHHHOHHICO" (by decide +kernel)) (
    block ⟨1947,15552⟩ ⟨17528,139968⟩ ⟨1947,15552⟩ "HHII" (by decide +kernel))))))
-- row 7131 15552 DDDDIIDDDIIDIIICOHHHHOOHOHHI
private theorem c15552_7131 : Covers 7131 15552 := certified 7131 15552 6017 13122 (by decide) (
    CollatzOneOddWords.append (block ⟨7131,15552⟩ ⟨6017,13122⟩ ⟨228197,497664⟩ "DDDDIIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7131,15552⟩ ⟨228197,497664⟩ ⟨50710,110592⟩ "IDIIICOHHH" (by decide +kernel)) (
    block ⟨7131,15552⟩ ⟨50710,110592⟩ ⟨7131,15552⟩ "HOOHOHHI" (by decide +kernel))))
-- row 12315 15552 ODDIDIICOHOHOOHHICOHHII
private theorem c15552_12315 : Covers 12315 15552 := certified 12315 15552 10947 13824 (by decide) (
    CollatzOneOddWords.append (block ⟨12315,15552⟩ ⟨10947,13824⟩ ⟨87577,110592⟩ "ODDIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12315,15552⟩ ⟨87577,110592⟩ ⟨55420,69984⟩ "OHOOHHICOH" (by decide +kernel)) (
    block ⟨12315,15552⟩ ⟨55420,69984⟩ ⟨12315,15552⟩ "HII" (by decide +kernel))))
private theorem c5184_1947 : Covers 1947 5184 := three 1947 5184 c15552_1947 c15552_7131 c15552_12315
-- row 3675 5184 ODDDDIDIIDDDIDIIICOHHHHHOOHHICOHHII
private theorem c5184_3675 : Covers 3675 5184 := certified 3675 5184 3101 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨3675,5184⟩ ⟨3101,4374⟩ ⟨88214,124416⟩ "ODDDDIDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3675,5184⟩ ⟨88214,124416⟩ ⟨313648,442368⟩ "DDIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3675,5184⟩ ⟨313648,442368⟩ ⟨22053,31104⟩ "HHHHOOHHIC" (by decide +kernel)) (
    block ⟨3675,5184⟩ ⟨22053,31104⟩ ⟨3675,5184⟩ "OHHII" (by decide +kernel)))))
private theorem c1728_219 : Covers 219 1728 := three 219 1728 c5184_219 c5184_1947 c5184_3675
-- row 1083 3456 DDIIDII
private theorem c3456_1083 : Covers 1083 3456 := certified 1083 3456 686 2187 (by decide) (
    block ⟨1083,3456⟩ ⟨686,2187⟩ ⟨1083,3456⟩ "DDIIDII" (by decide +kernel))
-- row 2811 6912 DDIDDDIDIICOHOHCOHHHHODDDDIDIDIIIIDIIICOHHHHOHHICOHHII
private theorem c6912_2811 : Covers 2811 6912 := certified 2811 6912 2669 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨2811,6912⟩ ⟨2669,6561⟩ ⟨33739,82944⟩ "DDIDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2811,6912⟩ ⟨33739,82944⟩ ⟨32026,78732⟩ "COHOHCOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2811,6912⟩ ⟨32026,78732⟩ ⟨683234,1679616⟩ "HODDDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2811,6912⟩ ⟨683234,1679616⟩ ⟨359888,884736⟩ "IIIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2811,6912⟩ ⟨359888,884736⟩ ⟨25304,62208⟩ "HHHHOHHICO" (by decide +kernel)) (
    block ⟨2811,6912⟩ ⟨25304,62208⟩ ⟨2811,6912⟩ "HHII" (by decide +kernel)))))))
-- row 6267 6912 DIDIIDII
private theorem c6912_6267 : Covers 6267 6912 := certified 6267 6912 5950 6561 (by decide) (
    block ⟨6267,6912⟩ ⟨5950,6561⟩ ⟨6267,6912⟩ "DIDIIDII" (by decide +kernel))
private theorem c3456_2811 : Covers 2811 3456 := two 2811 3456 c6912_2811 c6912_6267
private theorem c1728_1083 : Covers 1083 1728 := two 1083 1728 c3456_1083 c3456_2811
private theorem c864_219 : Covers 219 864 := two 219 864 c1728_219 c1728_1083
-- row 651 864 DIDII
private theorem c864_651 : Covers 651 864 := certified 651 864 550 729 (by decide) (
    block ⟨651,864⟩ ⟨550,729⟩ ⟨651,864⟩ "DIDII" (by decide +kernel))
theorem c432_219 : Covers 219 432 := two 219 432 c864_219 c864_651
-- row 3 432 DDII
private theorem c432_3 : Covers 3 432 := certified 3 432 2 243 (by decide) (
    block ⟨3,432⟩ ⟨2,243⟩ ⟨3,432⟩ "DDII" (by decide +kernel))
-- row 147 432 DDII
private theorem c432_147 : Covers 147 432 := certified 147 432 83 243 (by decide) (
    block ⟨147,432⟩ ⟨83,243⟩ ⟨147,432⟩ "DDII" (by decide +kernel))
-- row 291 432 DDII
private theorem c432_291 : Covers 291 432 := certified 291 432 164 243 (by decide) (
    block ⟨291,432⟩ ⟨164,243⟩ ⟨291,432⟩ "DDII" (by decide +kernel))
private theorem c144_3 : Covers 3 144 := three 3 144 c432_3 c432_147 c432_291
-- row 51 432 DDII
private theorem c432_51 : Covers 51 432 := certified 51 432 29 243 (by decide) (
    block ⟨51,432⟩ ⟨29,243⟩ ⟨51,432⟩ "DDII" (by decide +kernel))
-- row 195 432 DDII
private theorem c432_195 : Covers 195 432 := certified 195 432 110 243 (by decide) (
    block ⟨195,432⟩ ⟨110,243⟩ ⟨195,432⟩ "DDII" (by decide +kernel))
-- row 339 432 DDII
private theorem c432_339 : Covers 339 432 := certified 339 432 191 243 (by decide) (
    block ⟨339,432⟩ ⟨191,243⟩ ⟨339,432⟩ "DDII" (by decide +kernel))
private theorem c144_51 : Covers 51 144 := three 51 144 c432_51 c432_195 c432_339
-- row 99 432 DDII
private theorem c432_99 : Covers 99 432 := certified 99 432 56 243 (by decide) (
    block ⟨99,432⟩ ⟨56,243⟩ ⟨99,432⟩ "DDII" (by decide +kernel))
-- row 243 432 DDII
private theorem c432_243 : Covers 243 432 := certified 243 432 137 243 (by decide) (
    block ⟨243,432⟩ ⟨137,243⟩ ⟨243,432⟩ "DDII" (by decide +kernel))
-- row 387 432 DDII
private theorem c432_387 : Covers 387 432 := certified 387 432 218 243 (by decide) (
    block ⟨387,432⟩ ⟨218,243⟩ ⟨387,432⟩ "DDII" (by decide +kernel))
private theorem c144_99 : Covers 99 144 := three 99 144 c432_99 c432_243 c432_387
private theorem c48_3 : Covers 3 48 := three 3 48 c144_3 c144_51 c144_99
-- row 19 432 DDII
private theorem c432_19 : Covers 19 432 := certified 19 432 11 243 (by decide) (
    block ⟨19,432⟩ ⟨11,243⟩ ⟨19,432⟩ "DDII" (by decide +kernel))
-- row 163 432 DDII
private theorem c432_163 : Covers 163 432 := certified 163 432 92 243 (by decide) (
    block ⟨163,432⟩ ⟨92,243⟩ ⟨163,432⟩ "DDII" (by decide +kernel))
-- row 307 432 DDII
private theorem c432_307 : Covers 307 432 := certified 307 432 173 243 (by decide) (
    block ⟨307,432⟩ ⟨173,243⟩ ⟨307,432⟩ "DDII" (by decide +kernel))
private theorem c144_19 : Covers 19 144 := three 19 144 c432_19 c432_163 c432_307
-- row 67 432 OOH
private theorem c432_67 : Covers 67 432 := certified 67 432 59 384 (by decide) (
    block ⟨67,432⟩ ⟨59,384⟩ ⟨67,432⟩ "OOH" (by decide +kernel))
-- row 211 432 OOH
private theorem c432_211 : Covers 211 432 := certified 211 432 187 384 (by decide) (
    block ⟨211,432⟩ ⟨187,384⟩ ⟨211,432⟩ "OOH" (by decide +kernel))
-- row 355 432 OOH
private theorem c432_355 : Covers 355 432 := certified 355 432 315 384 (by decide) (
    block ⟨355,432⟩ ⟨315,384⟩ ⟨355,432⟩ "OOH" (by decide +kernel))
private theorem c144_67 : Covers 67 144 := three 67 144 c432_67 c432_211 c432_355
-- row 115 432 DDII
private theorem c432_115 : Covers 115 432 := certified 115 432 65 243 (by decide) (
    block ⟨115,432⟩ ⟨65,243⟩ ⟨115,432⟩ "DDII" (by decide +kernel))
-- row 259 432 COH
private theorem c432_259 : Covers 259 432 := certified 259 432 115 192 (by decide) (
    block ⟨259,432⟩ ⟨115,192⟩ ⟨259,432⟩ "COH" (by decide +kernel))
-- row 403 432 DDII
private theorem c432_403 : Covers 403 432 := certified 403 432 227 243 (by decide) (
    block ⟨403,432⟩ ⟨227,243⟩ ⟨403,432⟩ "DDII" (by decide +kernel))
private theorem c144_115 : Covers 115 144 := three 115 144 c432_115 c432_259 c432_403
private theorem c48_19 : Covers 19 48 := three 19 48 c144_19 c144_67 c144_115
-- row 35 432 O
private theorem c432_35 : Covers 35 432 := certified 35 432 23 288 (by decide) (
    block ⟨35,432⟩ ⟨23,288⟩ ⟨35,432⟩ "O" (by decide +kernel))
-- row 179 432 O
private theorem c432_179 : Covers 179 432 := certified 179 432 119 288 (by decide) (
    block ⟨179,432⟩ ⟨119,288⟩ ⟨179,432⟩ "O" (by decide +kernel))
-- row 323 432 O
private theorem c432_323 : Covers 323 432 := certified 323 432 215 288 (by decide) (
    block ⟨323,432⟩ ⟨215,288⟩ ⟨323,432⟩ "O" (by decide +kernel))
private theorem c144_35 : Covers 35 144 := three 35 144 c432_35 c432_179 c432_323
-- row 83 432 O
private theorem c432_83 : Covers 83 432 := certified 83 432 55 288 (by decide) (
    block ⟨83,432⟩ ⟨55,288⟩ ⟨83,432⟩ "O" (by decide +kernel))
-- row 227 432 O
private theorem c432_227 : Covers 227 432 := certified 227 432 151 288 (by decide) (
    block ⟨227,432⟩ ⟨151,288⟩ ⟨227,432⟩ "O" (by decide +kernel))
-- row 371 432 O
private theorem c432_371 : Covers 371 432 := certified 371 432 247 288 (by decide) (
    block ⟨371,432⟩ ⟨247,288⟩ ⟨371,432⟩ "O" (by decide +kernel))
private theorem c144_83 : Covers 83 144 := three 83 144 c432_83 c432_227 c432_371
-- row 131 432 O
private theorem c432_131 : Covers 131 432 := certified 131 432 87 288 (by decide) (
    block ⟨131,432⟩ ⟨87,288⟩ ⟨131,432⟩ "O" (by decide +kernel))
-- row 275 432 O
private theorem c432_275 : Covers 275 432 := certified 275 432 183 288 (by decide) (
    block ⟨275,432⟩ ⟨183,288⟩ ⟨275,432⟩ "O" (by decide +kernel))
-- row 419 432 O
private theorem c432_419 : Covers 419 432 := certified 419 432 279 288 (by decide) (
    block ⟨419,432⟩ ⟨279,288⟩ ⟨419,432⟩ "O" (by decide +kernel))
private theorem c144_131 : Covers 131 144 := three 131 144 c432_131 c432_275 c432_419
private theorem c48_35 : Covers 35 48 := three 35 48 c144_35 c144_83 c144_131
theorem c16_3 : Covers 3 16 := three 3 16 c48_3 c48_19 c48_35
-- row 1179 7776 DDIDDDIDDDIICOHCOHHHHICOHHHHICOHHII
private theorem c7776_1179 : Covers 1179 7776 := certified 1179 7776 590 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨1179,7776⟩ ⟨590,3888⟩ ⟨67112,442368⟩ "DDIDDDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1179,7776⟩ ⟨67112,442368⟩ ⟨37750,248832⟩ "IICOHCOHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1179,7776⟩ ⟨37750,248832⟩ ⟨7077,46656⟩ "HICOHHHHIC" (by decide +kernel)) (
    block ⟨1179,7776⟩ ⟨7077,46656⟩ ⟨1179,7776⟩ "OHHII" (by decide +kernel)))))
-- row 3771 7776 DDDIDIDDDDIICOHOOOOHHHHHHIDDIDIDIIDDIDIICOHOHOOHOHOHOHHHHIIDII
private theorem c7776_3771 : Covers 3771 7776 := certified 3771 7776 2122 4374 (by decide) (
    CollatzOneOddWords.append (block ⟨3771,7776⟩ ⟨2122,4374⟩ ⟨241424,497664⟩ "DDDIDIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3771,7776⟩ ⟨241424,497664⟩ ⟨611104,1259712⟩ "IICOHOOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3771,7776⟩ ⟨611104,1259712⟩ ⟨67898,139968⟩ "HHHHHIDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3771,7776⟩ ⟨67898,139968⟩ ⟨95371,196608⟩ "IDIIDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3771,7776⟩ ⟨95371,196608⟩ ⟨135793,279936⟩ "COHOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3771,7776⟩ ⟨135793,279936⟩ ⟨8486,17496⟩ "OHOHHHHIID" (by decide +kernel)) (
    block ⟨3771,7776⟩ ⟨8486,17496⟩ ⟨3771,7776⟩ "II" (by decide +kernel))))))))
-- row 6363 23328 DDIDDDIDIDDDIICOHOOOHOHHHHHHICOHHII
private theorem c23328_6363 : Covers 6363 23328 := certified 6363 23328 3182 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨6363,23328⟩ ⟨3182,11664⟩ ⟨120674,442368⟩ "DDIDDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6363,23328⟩ ⟨120674,442368⟩ ⟨1629098,5971968⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6363,23328⟩ ⟨1629098,5971968⟩ ⟨38181,139968⟩ "HOHHHHHHIC" (by decide +kernel)) (
    block ⟨6363,23328⟩ ⟨38181,139968⟩ ⟨6363,23328⟩ "OHHII" (by decide +kernel)))))
-- row 14139 23328 DDDDIIDIDDDIICOHOOOHOHOHHHHOHHIDII
private theorem c23328_14139 : Covers 14139 23328 := certified 14139 23328 7070 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨14139,23328⟩ ⟨7070,11664⟩ ⟨268132,442368⟩ "DDDDIIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14139,23328⟩ ⟨268132,442368⟩ ⟨904945,1492992⟩ "DIICOHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨14139,23328⟩ ⟨904945,1492992⟩ ⟨23861,39366⟩ "OHOHHHHOHH" (by decide +kernel)) (
    block ⟨14139,23328⟩ ⟨23861,39366⟩ ⟨14139,23328⟩ "IDII" (by decide +kernel)))))
-- row 21915 23328 OOOOOHOHCOHHII
private theorem c23328_21915 : Covers 21915 23328 := certified 21915 23328 15391 16384 (by decide) (
    CollatzOneOddWords.append (block ⟨21915,23328⟩ ⟨15391,16384⟩ ⟨197240,209952⟩ "OOOOOHOHCO" (by decide +kernel)) (
    block ⟨21915,23328⟩ ⟨197240,209952⟩ ⟨21915,23328⟩ "HHII" (by decide +kernel)))
private theorem c7776_6363 : Covers 6363 7776 := three 6363 7776 c23328_6363 c23328_14139 c23328_21915
private theorem c2592_1179 : Covers 1179 2592 := three 1179 2592 c7776_1179 c7776_3771 c7776_6363
-- row 2475 2592 DIDII
private theorem c2592_2475 : Covers 2475 2592 := certified 2475 2592 2089 2187 (by decide) (
    block ⟨2475,2592⟩ ⟨2089,2187⟩ ⟨2475,2592⟩ "DIDII" (by decide +kernel))
theorem c1296_1179 : Covers 1179 1296 := two 1179 1296 c2592_1179 c2592_2475
-- row 165615 165888 DDDDDIDDDIDDIIDIIIIICOHHOOHHIDIIICOHHHHOHCOHHII
theorem c165888_165615 : Covers 165615 165888 := certified 165615 165888 117904 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨165615,165888⟩ ⟨117904,118098⟩ ⟨13414853,13436928⟩ "DDDDDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨165615,165888⟩ ⟨13414853,13436928⟩ ⟨6281119,6291456⟩ "DDIIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨165615,165888⟩ ⟨6281119,6291456⟩ ⟨5299694,5308416⟩ "COHHOOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨165615,165888⟩ ⟨5299694,5308416⟩ ⟨662462,663552⟩ "IIICOHHHHO" (by decide +kernel)) (
    block ⟨165615,165888⟩ ⟨662462,663552⟩ ⟨165615,165888⟩ "HCOHHII" (by decide +kernel))))))
-- row 1887 3456 OOOHODDIIIII
theorem c3456_1887 : Covers 1887 3456 := certified 1887 3456 1415 2592 (by decide) (
    CollatzOneOddWords.append (block ⟨1887,3456⟩ ⟨1415,2592⟩ ⟨4247,7776⟩ "OOOHODDIII" (by decide +kernel)) (
    block ⟨1887,3456⟩ ⟨4247,7776⟩ ⟨1887,3456⟩ "II" (by decide +kernel)))
-- row 183 432 COHCOHHII
theorem c432_183 : Covers 183 432 := certified 183 432 163 384 (by decide) (
    block ⟨183,432⟩ ⟨163,384⟩ ⟨183,432⟩ "COHCOHHII" (by decide +kernel))
end CollatzOneOddTable
