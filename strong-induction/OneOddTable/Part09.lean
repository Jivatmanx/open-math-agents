import CollatzOneOddWords

namespace CollatzOneOddTable
open CollatzOneOddWords
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

-- row 6303 41472 ODDIICODDDDIIIDIIIDIIICOHHHHOHOHHI
private theorem c41472_6303 : Covers 6303 41472 := certified 6303 41472 5983 39366 (by decide) (
    CollatzOneOddWords.append (block ⟨6303,41472⟩ ⟨5983,39366⟩ ⟨574384,3779136⟩ "ODDIICODDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6303,41472⟩ ⟨574384,3779136⟩ ⟨268937,1769472⟩ "DIIIDIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6303,41472⟩ ⟨268937,1769472⟩ ⟨25213,165888⟩ "IICOHHHHOH" (by decide +kernel)) (
    block ⟨6303,41472⟩ ⟨25213,165888⟩ ⟨6303,41472⟩ "OHHI" (by decide +kernel)))))
-- row 20127 124416 ODDIIDDDDDIDDIIDIDIIDIICOHOHHHHHHOHOHHI
private theorem c124416_20127 : Covers 20127 124416 := certified 20127 124416 19105 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨20127,124416⟩ ⟨19105,118098⟩ ⟨1630304,10077696⟩ "ODDIIDDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20127,124416⟩ ⟨1630304,10077696⟩ ⟨2290027,14155776⟩ "IDDIIDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20127,124416⟩ ⟨2290027,14155776⟩ ⟨858760,5308416⟩ "DIICOHOHHH" (by decide +kernel)) (
    block ⟨20127,124416⟩ ⟨858760,5308416⟩ ⟨20127,124416⟩ "HHHOHOHHI" (by decide +kernel)))))
-- row 61599 124416 ODDIICODDDDIIIDIIIDIIIICOHHOHHOHOHHI
private theorem c124416_61599 : Covers 61599 124416 := certified 61599 124416 58471 118098 (by decide) (
    CollatzOneOddWords.append (block ⟨61599,124416⟩ ⟨58471,118098⟩ ⟨5613232,11337408⟩ "ODDIICODDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨61599,124416⟩ ⟨5613232,11337408⟩ ⟨2628233,5308416⟩ "DIIIDIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨61599,124416⟩ ⟨2628233,5308416⟩ ⟨328529,663552⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨61599,124416⟩ ⟨328529,663552⟩ ⟨61599,124416⟩ "OHOHHI" (by decide +kernel)))))
-- row 103071 373248 ODDIICOHCOHOHHHCOHHII
private theorem c373248_103071 : Covers 103071 373248 := certified 103071 373248 81439 294912 (by decide) (
    CollatzOneOddWords.append (block ⟨103071,373248⟩ ⟨81439,294912⟩ ⟨2198858,7962624⟩ "ODDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨103071,373248⟩ ⟨2198858,7962624⟩ ⟨154607,559872⟩ "HOHHHCOHHI" (by decide +kernel)) (
    block ⟨103071,373248⟩ ⟨154607,559872⟩ ⟨103071,373248⟩ "I" (by decide +kernel))))
-- row 227487 373248 DDDDIDIICOHOHCOHHOHHHHI
private theorem c373248_227487 : Covers 227487 373248 := certified 227487 373248 202211 331776 (by decide) (
    CollatzOneOddWords.append (block ⟨227487,373248⟩ ⟨202211,331776⟩ ⟨8627666,14155776⟩ "DDDDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨227487,373248⟩ ⟨8627666,14155776⟩ ⟨1364924,2239488⟩ "HOHCOHHOHH" (by decide +kernel)) (
    block ⟨227487,373248⟩ ⟨1364924,2239488⟩ ⟨227487,373248⟩ "HHI" (by decide +kernel))))
-- row 351903 1119744 OODDDDIDIDIICOHOHOHOOOOHCOHOHHHHOHHIDIIIII
private theorem c1119744_351903 : Covers 351903 1119744 := certified 351903 1119744 278047 884736 (by decide) (
    CollatzOneOddWords.append (block ⟨351903,1119744⟩ ⟨278047,884736⟩ ⟨17795042,56623104⟩ "OODDDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨351903,1119744⟩ ⟨17795042,56623104⟩ ⟨15014567,47775744⟩ "IICOHOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨351903,1119744⟩ ⟨15014567,47775744⟩ ⟨21378164,68024448⟩ "OOOHCOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨351903,1119744⟩ ⟨21378164,68024448⟩ ⟨791783,2519424⟩ "HHOHHIDIII" (by decide +kernel)) (
    block ⟨351903,1119744⟩ ⟨791783,2519424⟩ ⟨351903,1119744⟩ "II" (by decide +kernel))))))
-- row 725151 1119744 DDDIICOHOOOHHOHOHHI
private theorem c1119744_725151 : Covers 725151 1119744 := certified 725151 1119744 572959 884736 (by decide) (
    CollatzOneOddWords.append (block ⟨725151,1119744⟩ ⟨572959,884736⟩ ⟨10313261,15925248⟩ "DDDIICOHOO" (by decide +kernel)) (
    block ⟨725151,1119744⟩ ⟨10313261,15925248⟩ ⟨725151,1119744⟩ "OHHOHOHHI" (by decide +kernel)))
-- row 1098399 1119744 ODDDDDDIIDIIICOHHHHOOHCOHODDIICOHCOHHOHHIDIICOHOHHHHIIII
private theorem c1119744_1098399 : Covers 1098399 1119744 := certified 1098399 1119744 976355 995328 (by decide) (
    CollatzOneOddWords.append (block ⟨1098399,1119744⟩ ⟨976355,995328⟩ ⟨83315654,84934656⟩ "ODDDDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1098399,1119744⟩ ⟨83315654,84934656⟩ ⟨10414457,10616832⟩ "IIICOHHHHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1098399,1119744⟩ ⟨10414457,10616832⟩ ⟨46865059,47775744⟩ "OHCOHODDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1098399,1119744⟩ ⟨46865059,47775744⟩ ⟨44485193,45349632⟩ "COHCOHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1098399,1119744⟩ ⟨44485193,45349632⟩ ⟨22242596,22674816⟩ "IDIICOHOHH" (by decide +kernel)) (
    block ⟨1098399,1119744⟩ ⟨22242596,22674816⟩ ⟨1098399,1119744⟩ "HHIIII" (by decide +kernel)))))))
private theorem c373248_351903 : Covers 351903 373248 := three 351903 373248 c1119744_351903 c1119744_725151 c1119744_1098399
private theorem c124416_103071 : Covers 103071 124416 := three 103071 124416 c373248_103071 c373248_227487 c373248_351903
private theorem c41472_20127 : Covers 20127 41472 := three 20127 41472 c124416_20127 c124416_61599 c124416_103071
-- row 33951 1119744 ODDIIDDDIDDDDDIIIIDIIIIICOHHOOHHOHHOHOHHI
private theorem c1119744_33951 : Covers 33951 1119744 := certified 33951 1119744 32227 1062882 (by decide) (
    CollatzOneOddWords.append (block ⟨33951,1119744⟩ ⟨32227,1062882⟩ ⟨916682,30233088⟩ "ODDIIDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33951,1119744⟩ ⟨916682,30233088⟩ ⟨3862889,127401984⟩ "DDDDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33951,1119744⟩ ⟨3862889,127401984⟩ ⟨1931444,63700992⟩ "IIIICOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33951,1119744⟩ ⟨1931444,63700992⟩ ⟨50927,1679616⟩ "HHOHHOHOHH" (by decide +kernel)) (
    block ⟨33951,1119744⟩ ⟨50927,1679616⟩ ⟨33951,1119744⟩ "I" (by decide +kernel))))))
-- row 407199 1119744 OODDDDIDIIICOHHHHIDIDIIIDDIDIDIICOHOHOHCOHODDIICOHCOHHOHHIDIICOHOHHHHIIII
private theorem c1119744_407199 : Covers 407199 1119744 := certified 407199 1119744 343575 944784 (by decide) (
    CollatzOneOddWords.append (block ⟨407199,1119744⟩ ⟨343575,944784⟩ ⟨7329611,20155392⟩ "OODDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨407199,1119744⟩ ⟨7329611,20155392⟩ ⟨1221601,3359232⟩ "ICOHHHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨407199,1119744⟩ ⟨1221601,3359232⟩ ⟨5147810,14155776⟩ "DIIIDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨407199,1119744⟩ ⟨5147810,14155776⟩ ⟨8686929,23887872⟩ "IICOHOHOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨407199,1119744⟩ ⟨8686929,23887872⟩ ⟨39091183,107495424⟩ "OHODDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨407199,1119744⟩ ⟨39091183,107495424⟩ ⟨14659193,40310784⟩ "COHHOHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨407199,1119744⟩ ⟨14659193,40310784⟩ ⟨1374299,3779136⟩ "ICOHOHHHHI" (by decide +kernel)) (
    block ⟨407199,1119744⟩ ⟨1374299,3779136⟩ ⟨407199,1119744⟩ "III" (by decide +kernel)))))))))
-- row 780447 1119744 ODDIDDIIDIIDDDIIDDDIDIIDIICOHOHHHHHOOHHOHOHHI
private theorem c1119744_780447 : Covers 780447 1119744 := certified 780447 1119744 740815 1062882 (by decide) (
    CollatzOneOddWords.append (block ⟨780447,1119744⟩ ⟨740815,1062882⟩ ⟨7024025,10077696⟩ "ODDIDDIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨780447,1119744⟩ ⟨7024025,10077696⟩ ⟨88797541,127401984⟩ "IDDDIIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨780447,1119744⟩ ⟨88797541,127401984⟩ ⟨236793440,339738624⟩ "DIIDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨780447,1119744⟩ ⟨236793440,339738624⟩ ⟨6243578,8957952⟩ "HHHHHOOHHO" (by decide +kernel)) (
    block ⟨780447,1119744⟩ ⟨6243578,8957952⟩ ⟨780447,1119744⟩ "HOHHI" (by decide +kernel))))))
private theorem c373248_33951 : Covers 33951 373248 := three 33951 373248 c1119744_33951 c1119744_407199 c1119744_780447
-- row 158367 373248 OODDDDIDIIICOHHHHIDIDIIIDDIDDDIICOHOOOHCOHHHCOHOHHHHIIIII
private theorem c373248_158367 : Covers 158367 373248 := certified 158367 373248 133623 314928 (by decide) (
    CollatzOneOddWords.append (block ⟨158367,373248⟩ ⟨133623,314928⟩ ⟨2850635,6718464⟩ "OODDDDIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨158367,373248⟩ ⟨2850635,6718464⟩ ⟨475105,1119744⟩ "ICOHHHHIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨158367,373248⟩ ⟨475105,1119744⟩ ⟨6006248,14155776⟩ "DIIIDDIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨158367,373248⟩ ⟨6006248,14155776⟩ ⟨30406629,71663616⟩ "IICOHOOOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨158367,373248⟩ ⟨30406629,71663616⟩ ⟨4810424,11337408⟩ "OHHHCOHOHH" (by decide +kernel)) (
    block ⟨158367,373248⟩ ⟨4810424,11337408⟩ ⟨158367,373248⟩ "HHIIIII" (by decide +kernel)))))))
-- row 282783 373248 ODDIIDDDIDDDDDIIIIDIIIICOHHOHHOHHOHOHHI
private theorem c373248_282783 : Covers 282783 373248 := certified 282783 373248 268423 354294 (by decide) (
    CollatzOneOddWords.append (block ⟨282783,373248⟩ ⟨268423,354294⟩ ⟨7635146,10077696⟩ "ODDIIDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282783,373248⟩ ⟨7635146,10077696⟩ ⟨32174441,42467328⟩ "DDDDIIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨282783,373248⟩ ⟨32174441,42467328⟩ ⟨4021805,5308416⟩ "IIICOHHOHH" (by decide +kernel)) (
    block ⟨282783,373248⟩ ⟨4021805,5308416⟩ ⟨282783,373248⟩ "OHHOHOHHI" (by decide +kernel)))))
private theorem c124416_33951 : Covers 33951 124416 := three 33951 124416 c373248_33951 c373248_158367 c373248_282783
-- row 75423 124416 ODDDDDDIDDIDIDIIICOHHHHHHHOOHOHHI
private theorem c124416_75423 : Covers 75423 124416 := certified 75423 124416 56567 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨75423,124416⟩ ⟨56567,93312⟩ ⟨14481236,23887872⟩ "ODDDDDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨75423,124416⟩ ⟨14481236,23887872⟩ ⟨17162944,28311552⟩ "IDIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨75423,124416⟩ ⟨17162944,28311552⟩ ⟨452540,746496⟩ "HHHHHHOOHO" (by decide +kernel)) (
    block ⟨75423,124416⟩ ⟨452540,746496⟩ ⟨75423,124416⟩ "HHI" (by decide +kernel)))))
-- row 116895 124416 DDIICOHOOHOHHI
private theorem c124416_116895 : Covers 116895 124416 := certified 116895 124416 103907 110592 (by decide) (
    CollatzOneOddWords.append (block ⟨116895,124416⟩ ⟨103907,110592⟩ ⟨467581,497664⟩ "DDIICOHOOH" (by decide +kernel)) (
    block ⟨116895,124416⟩ ⟨467581,497664⟩ ⟨116895,124416⟩ "OHHI" (by decide +kernel)))
private theorem c41472_33951 : Covers 33951 41472 := three 33951 41472 c124416_33951 c124416_75423 c124416_116895
theorem c13824_6303 : Covers 6303 13824 := three 6303 13824 c41472_6303 c41472_20127 c41472_33951
-- row 171 2592 DIDII
private theorem c2592_171 : Covers 171 2592 := certified 171 2592 145 2187 (by decide) (
    block ⟨171,2592⟩ ⟨145,2187⟩ ⟨171,2592⟩ "DIDII" (by decide +kernel))
-- row 1467 23328 ODDIICOHOOHOHOHHI
private theorem c23328_1467 : Covers 1467 23328 := certified 1467 23328 1159 18432 (by decide) (
    CollatzOneOddWords.append (block ⟨1467,23328⟩ ⟨1159,18432⟩ ⟨15650,248832⟩ "ODDIICOHOO" (by decide +kernel)) (
    block ⟨1467,23328⟩ ⟨15650,248832⟩ ⟨1467,23328⟩ "HOHOHHI" (by decide +kernel)))
-- row 9243 23328 DDDDDDDDIDIDIIDIIIICOHHOHHICOHHOHHHOHHI
private theorem c23328_9243 : Covers 9243 23328 := certified 9243 23328 7799 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨9243,23328⟩ ⟨7799,19683⟩ ⟨2662058,6718464⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9243,23328⟩ ⟨2662058,6718464⟩ ⟨1869645,4718592⟩ "IDIIDIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨9243,23328⟩ ⟨1869645,4718592⟩ ⟨394378,995328⟩ "OHHOHHICOH" (by decide +kernel)) (
    block ⟨9243,23328⟩ ⟨394378,995328⟩ ⟨9243,23328⟩ "HOHHHOHHI" (by decide +kernel)))))
-- row 17019 23328 DDDDIICOHCOHHIDDIDIDDDDIIIIDIIICOHHHHOHHOHOHOHHI
private theorem c23328_17019 : Covers 17019 23328 := certified 17019 23328 14360 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨17019,23328⟩ ⟨14360,19683⟩ ⟨689277,944784⟩ "DDDDIICOHC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17019,23328⟩ ⟨689277,944784⟩ ⟨1225378,1679616⟩ "OHHIDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17019,23328⟩ ⟨1225378,1679616⟩ ⟨1721243,2359296⟩ "DDDIIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨17019,23328⟩ ⟨1721243,2359296⟩ ⟨121025,165888⟩ "ICOHHHHOHH" (by decide +kernel)) (
    block ⟨17019,23328⟩ ⟨121025,165888⟩ ⟨17019,23328⟩ "OHOHOHHI" (by decide +kernel))))))
private theorem c7776_1467 : Covers 1467 7776 := three 1467 7776 c23328_1467 c23328_9243 c23328_17019
-- row 4059 7776 DDDDIICODDIDIIIDIIICOHHHHOHOHOHHI
private theorem c7776_4059 : Covers 4059 7776 := certified 4059 7776 3425 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨4059,7776⟩ ⟨3425,6561⟩ ⟨438392,839808⟩ "DDDDIICODD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4059,7776⟩ ⟨438392,839808⟩ ⟨307893,589824⟩ "IDIIIDIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4059,7776⟩ ⟨307893,589824⟩ ⟨24356,46656⟩ "OHHHHOHOHO" (by decide +kernel)) (
    block ⟨4059,7776⟩ ⟨24356,46656⟩ ⟨4059,7776⟩ "HHI" (by decide +kernel)))))
-- row 6651 7776 DDDDDDDDIDIDIIDIIICOHHHHICOHHOHHHOHHI
private theorem c7776_6651 : Covers 6651 7776 := certified 6651 7776 5612 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨6651,7776⟩ ⟨5612,6561⟩ ⟨1915562,2239488⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6651,7776⟩ ⟨1915562,2239488⟩ ⟨3027056,3538944⟩ "IDIIDIIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨6651,7776⟩ ⟨3027056,3538944⟩ ⟨212840,248832⟩ "HHHHICOHHO" (by decide +kernel)) (
    block ⟨6651,7776⟩ ⟨212840,248832⟩ ⟨6651,7776⟩ "HHHOHHI" (by decide +kernel)))))
private theorem c2592_1467 : Covers 1467 2592 := three 1467 2592 c7776_1467 c7776_4059 c7776_6651
private theorem c1296_171 : Covers 171 1296 := two 171 1296 c2592_171 c2592_1467
-- row 603 1296 DDIDIICOHOHCOHHII
private theorem c1296_603 : Covers 603 1296 := certified 603 1296 302 648 (by decide) (
    CollatzOneOddWords.append (block ⟨603,1296⟩ ⟨302,648⟩ ⟨2414,5184⟩ "DDIDIICOHO" (by decide +kernel)) (
    block ⟨603,1296⟩ ⟨2414,5184⟩ ⟨603,1296⟩ "HCOHHII" (by decide +kernel)))
-- row 1035 2592 DIDII
private theorem c2592_1035 : Covers 1035 2592 := certified 1035 2592 874 2187 (by decide) (
    block ⟨1035,2592⟩ ⟨874,2187⟩ ⟨1035,2592⟩ "DIDII" (by decide +kernel))
-- row 2331 7776 DDDDIDDIDDIDIIDIICOHOHHHHHOHOHHI
private theorem c7776_2331 : Covers 2331 7776 := certified 2331 7776 1967 6561 (by decide) (
    CollatzOneOddWords.append (block ⟨2331,7776⟩ ⟨1967,6561⟩ ⟨223796,746496⟩ "DDDDIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2331,7776⟩ ⟨223796,746496⟩ ⟨265237,884736⟩ "IDIIDIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨2331,7776⟩ ⟨265237,884736⟩ ⟨6994,23328⟩ "OHHHHHOHOH" (by decide +kernel)) (
    block ⟨2331,7776⟩ ⟨6994,23328⟩ ⟨2331,7776⟩ "HI" (by decide +kernel)))))
-- row 4923 69984 DDIDDDIDIDIDIICOHOHOHOHODDIDDIDIIIIDIIICOHHHHOHHOOHOHOHHI
private theorem c69984_4923 : Covers 4923 69984 := certified 4923 69984 4154 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨4923,69984⟩ ⟨4154,59049⟩ ⟨157538,2239488⟩ "DDIDDDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4923,69984⟩ ⟨157538,2239488⟩ ⟨236306,3359232⟩ "IDIICOHOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4923,69984⟩ ⟨236306,3359232⟩ ⟨945229,13436928⟩ "HOHODDIDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4923,69984⟩ ⟨945229,13436928⟩ ⟨663861,9437184⟩ "DIIIIDIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨4923,69984⟩ ⟨663861,9437184⟩ ⟨52514,746496⟩ "OHHHHOHHOO" (by decide +kernel)) (
    block ⟨4923,69984⟩ ⟨52514,746496⟩ ⟨4923,69984⟩ "HOHOHHI" (by decide +kernel)))))))
-- row 28251 209952 DDDDIDDIDDIDIDDIIIDIIICOHHHHOHCOHHOOHHHOHHI
private theorem c209952_28251 : Covers 28251 209952 := certified 28251 209952 23837 177147 (by decide) (
    CollatzOneOddWords.append (block ⟨28251,209952⟩ ⟨23837,177147⟩ ⟨2712116,20155392⟩ "DDDDIDDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28251,209952⟩ ⟨2712116,20155392⟩ ⟨3809609,28311552⟩ "IDIDDIIIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28251,209952⟩ ⟨3809609,28311552⟩ ⟨357151,2654208⟩ "IICOHHHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨28251,209952⟩ ⟨357151,2654208⟩ ⟨169508,1259712⟩ "COHHOOHHHO" (by decide +kernel)) (
    block ⟨28251,209952⟩ ⟨169508,1259712⟩ ⟨28251,209952⟩ "HHI" (by decide +kernel))))))
-- row 98235 209952 DDDDIIDDIICODDIDIIDDIICOHOOHOHOHHOHOHOHHHHOHHIDII
private theorem c209952_98235 : Covers 98235 209952 := certified 98235 209952 49118 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨98235,209952⟩ ⟨49118,104976⟩ ⟨620947,1327104⟩ "DDDDIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨98235,209952⟩ ⟨620947,1327104⟩ ⟨26493740,56623104⟩ "CODDIDIIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨98235,209952⟩ ⟨26493740,56623104⟩ ⟨22354093,47775744⟩ "IICOHOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨98235,209952⟩ ⟨22354093,47775744⟩ ⟨1768244,3779136⟩ "OHHOHOHOHH" (by decide +kernel)) (
    block ⟨98235,209952⟩ ⟨1768244,3779136⟩ ⟨98235,209952⟩ "HHOHHIDII" (by decide +kernel))))))
-- row 168219 209952 DDDDIIIDDDIDIDDDIICOHOOOHOHHHHHCOHHHHICOHHII
private theorem c209952_168219 : Covers 168219 209952 := certified 168219 209952 84110 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨168219,209952⟩ ⟨84110,104976⟩ ⟨3189944,3981312⟩ "DDDDIIIDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨168219,209952⟩ ⟨3189944,3981312⟩ ⟨45368078,56623104⟩ "IDIDDDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨168219,209952⟩ ⟨45368078,56623104⟩ ⟨3588686,4478976⟩ "HOOOHOHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨168219,209952⟩ ⟨3588686,4478976⟩ ⟨1513976,1889568⟩ "HCOHHHHICO" (by decide +kernel)) (
    block ⟨168219,209952⟩ ⟨1513976,1889568⟩ ⟨168219,209952⟩ "HHII" (by decide +kernel))))))
private theorem c69984_28251 : Covers 28251 69984 := three 28251 69984 c209952_28251 c209952_98235 c209952_168219
-- row 51579 69984 DDIICOHOOOHOHOHHI
private theorem c69984_51579 : Covers 51579 69984 := certified 51579 69984 40754 55296 (by decide) (
    CollatzOneOddWords.append (block ⟨51579,69984⟩ ⟨40754,55296⟩ ⟨550178,746496⟩ "DDIICOHOOO" (by decide +kernel)) (
    block ⟨51579,69984⟩ ⟨550178,746496⟩ ⟨51579,69984⟩ "HOHOHHI" (by decide +kernel)))
private theorem c23328_4923 : Covers 4923 23328 := three 4923 23328 c69984_4923 c69984_28251 c69984_51579
-- row 12699 23328 DDIDIDDIDIICOHOHOOHHHCOHHII
private theorem c23328_12699 : Covers 12699 23328 := certified 12699 23328 6350 11664 (by decide) (
    CollatzOneOddWords.append (block ⟨12699,23328⟩ ⟨6350,11664⟩ ⟨80273,147456⟩ "DDIDIDDIDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨12699,23328⟩ ⟨80273,147456⟩ ⟨50798,93312⟩ "ICOHOHOOHH" (by decide +kernel)) (
    block ⟨12699,23328⟩ ⟨50798,93312⟩ ⟨12699,23328⟩ "HCOHHII" (by decide +kernel))))
-- row 20475 23328 DDDDIIDIDDDIIDIIICOHHHHOOHOHOHHI
private theorem c23328_20475 : Covers 20475 23328 := certified 20475 23328 17276 19683 (by decide) (
    CollatzOneOddWords.append (block ⟨20475,23328⟩ ⟨17276,19683⟩ ⟨655204,746496⟩ "DDDDIIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20475,23328⟩ ⟨655204,746496⟩ ⟨776536,884736⟩ "DIIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨20475,23328⟩ ⟨776536,884736⟩ ⟨61426,69984⟩ "HHHOOHOHOH" (by decide +kernel)) (
    block ⟨20475,23328⟩ ⟨61426,69984⟩ ⟨20475,23328⟩ "HI" (by decide +kernel)))))
private theorem c7776_4923 : Covers 4923 7776 := three 4923 7776 c23328_4923 c23328_12699 c23328_20475
-- row 7515 7776 DDIDIDDDDIICOHOOOOHHHHHHII
private theorem c7776_7515 : Covers 7515 7776 := certified 7515 7776 3758 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨7515,7776⟩ ⟨3758,3888⟩ ⟨142517,147456⟩ "DDIDIDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨7515,7776⟩ ⟨142517,147456⟩ ⟨270560,279936⟩ "ICOHOOOOHH" (by decide +kernel)) (
    block ⟨7515,7776⟩ ⟨270560,279936⟩ ⟨7515,7776⟩ "HHHHII" (by decide +kernel))))
private theorem c2592_2331 : Covers 2331 2592 := three 2331 2592 c7776_2331 c7776_4923 c7776_7515
private theorem c1296_1035 : Covers 1035 1296 := two 1035 1296 c2592_1035 c2592_2331
theorem c432_171 : Covers 171 432 := three 171 432 c1296_171 c1296_603 c1296_1035
-- row 7 3456 DDIDIII
private theorem c3456_7 : Covers 7 3456 := certified 7 3456 5 2187 (by decide) (
    block ⟨7,3456⟩ ⟨5,2187⟩ ⟨7,3456⟩ "DDIDIII" (by decide +kernel))
-- row 1735 3456 DDDIDIDIICOHOHOHCOHHHHIDIDIII
private theorem c3456_1735 : Covers 1735 3456 := certified 1735 3456 1465 2916 (by decide) (
    CollatzOneOddWords.append (block ⟨1735,3456⟩ ⟨1465,2916⟩ ⟨27777,55296⟩ "DDDIDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨1735,3456⟩ ⟨27777,55296⟩ ⟨13184,26244⟩ "OHOHOHCOHH" (by decide +kernel)) (
    block ⟨1735,3456⟩ ⟨13184,26244⟩ ⟨1735,3456⟩ "HHIDIDIII" (by decide +kernel))))
private theorem c1728_7 : Covers 7 1728 := two 7 1728 c3456_7 c3456_1735
-- row 871 1728 ODDIDDDDDIICOHCOHHOOHHIDIIICOHHHHICODDIDIIIIDIIICOHHHHOHHI
private theorem c1728_871 : Covers 871 1728 := certified 871 1728 735 1458 (by decide) (
    CollatzOneOddWords.append (block ⟨871,1728⟩ ⟨735,1458⟩ ⟨62741,124416⟩ "ODDIDDDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨871,1728⟩ ⟨62741,124416⟩ ⟨238220,472392⟩ "ICOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨871,1728⟩ ⟨238220,472392⟩ ⟨52936,104976⟩ "HHIDIIICOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨871,1728⟩ ⟨52936,104976⟩ ⟨105866,209952⟩ "HHHICODDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨871,1728⟩ ⟨105866,209952⟩ ⟨55760,110592⟩ "IIIIDIIICO" (by decide +kernel)) (
    block ⟨871,1728⟩ ⟨55760,110592⟩ ⟨871,1728⟩ "HHHHOHHI" (by decide +kernel)))))))
private theorem c864_7 : Covers 7 864 := two 7 864 c1728_7 c1728_871
-- row 439 864 DDIII
private theorem c864_439 : Covers 439 864 := certified 439 864 371 729 (by decide) (
    block ⟨439,864⟩ ⟨371,729⟩ ⟨439,864⟩ "DDIII" (by decide +kernel))
private theorem c432_7 : Covers 7 432 := two 7 432 c864_7 c864_439
-- row 151 432 COH
private theorem c432_151 : Covers 151 432 := certified 151 432 67 192 (by decide) (
    block ⟨151,432⟩ ⟨67,192⟩ ⟨151,432⟩ "COH" (by decide +kernel))
-- row 295 864 DDDDDDDIICOHCOHHOOOOOOHHIDIIIIIIICOHHOOOOHHIDIIIIICOHHOOHHIDIII
private theorem c864_295 : Covers 295 864 := certified 295 864 148 432 (by decide) (
    CollatzOneOddWords.append (block ⟨295,864⟩ ⟨148,432⟩ ⟨25257,73728⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨295,864⟩ ⟨25257,73728⟩ ⟨107891,314928⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨295,864⟩ ⟨107891,314928⟩ ⟨15983,46656⟩ "OOHHIDIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨295,864⟩ ⟨15983,46656⟩ ⟨17981,52488⟩ "IIICOHHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨295,864⟩ ⟨17981,52488⟩ ⟨1183,3456⟩ "OHHIDIIIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨295,864⟩ ⟨1183,3456⟩ ⟨998,2916⟩ "COHHOOHHID" (by decide +kernel)) (
    block ⟨295,864⟩ ⟨998,2916⟩ ⟨295,864⟩ "III" (by decide +kernel))))))))
-- row 727 864 DDIII
private theorem c864_727 : Covers 727 864 := certified 727 864 614 729 (by decide) (
    block ⟨727,864⟩ ⟨614,729⟩ ⟨727,864⟩ "DDIII" (by decide +kernel))
private theorem c432_295 : Covers 295 432 := two 295 432 c864_295 c864_727
private theorem c144_7 : Covers 7 144 := three 7 144 c432_7 c432_151 c432_295
-- row 55 432 DDDDDIDIIICOHHHHH
private theorem c432_55 : Covers 55 432 := certified 55 432 31 243 (by decide) (
    CollatzOneOddWords.append (block ⟨55,432⟩ ⟨31,243⟩ ⟨391,3072⟩ "DDDDDIDIII" (by decide +kernel)) (
    block ⟨55,432⟩ ⟨391,3072⟩ ⟨55,432⟩ "COHHHHH" (by decide +kernel)))
-- row 199 864 DDDIICOHCOHHOOHHIDIII
private theorem c864_199 : Covers 199 864 := certified 199 864 100 432 (by decide) (
    CollatzOneOddWords.append (block ⟨199,864⟩ ⟨100,432⟩ ⟨3596,15552⟩ "DDDIICOHCO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨199,864⟩ ⟨3596,15552⟩ ⟨299,1296⟩ "HHOOHHIDII" (by decide +kernel)) (
    block ⟨199,864⟩ ⟨299,1296⟩ ⟨199,864⟩ "I" (by decide +kernel))))
-- row 631 864 DDIII
private theorem c864_631 : Covers 631 864 := certified 631 864 533 729 (by decide) (
    block ⟨631,864⟩ ⟨533,729⟩ ⟨631,864⟩ "DDIII" (by decide +kernel))
private theorem c432_199 : Covers 199 432 := two 199 432 c864_199 c864_631
-- row 343 1296 DDDDDDDIICOHCOHHOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHI
private theorem c1296_343 : Covers 343 1296 := certified 343 1296 229 864 (by decide) (
    CollatzOneOddWords.append (block ⟨343,1296⟩ ⟨229,864⟩ ⟨39081,147456⟩ "DDDDDDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨343,1296⟩ ⟨39081,147456⟩ ⟨166940,629856⟩ "OHCOHHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨343,1296⟩ ⟨166940,629856⟩ ⟨21981,82944⟩ "HHIDIIIIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨343,1296⟩ ⟨21981,82944⟩ ⟨4121,15552⟩ "OHHOOHHIDI" (by decide +kernel)) (
    block ⟨343,1296⟩ ⟨4121,15552⟩ ⟨343,1296⟩ "IICOHHHHI" (by decide +kernel))))))
-- row 775 3888 DDDDDDDDIDIIICOHHHHHOOOHODDIIIDDIDIIICOHHHHHOHHHOH
private theorem c3888_775 : Covers 775 3888 := certified 775 3888 581 2916 (by decide) (
    CollatzOneOddWords.append (block ⟨775,3888⟩ ⟨581,2916⟩ ⟨198314,995328⟩ "DDDDDDDDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨775,3888⟩ ⟨198314,995328⟩ ⟨8263,41472⟩ "IIICOHHHHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨775,3888⟩ ⟨8263,41472⟩ ⟨24791,124416⟩ "OOOHODDIII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨775,3888⟩ ⟨24791,124416⟩ ⟨88144,442368⟩ "DDIDIIICOH" (by decide +kernel)) (
    block ⟨775,3888⟩ ⟨88144,442368⟩ ⟨775,3888⟩ "HHHHOHHHOH" (by decide +kernel))))))
-- row 2071 7776 DDIII
private theorem c7776_2071 : Covers 2071 7776 := certified 2071 7776 1748 6561 (by decide) (
    block ⟨2071,7776⟩ ⟨1748,6561⟩ ⟨2071,7776⟩ "DDIII" (by decide +kernel))
-- row 5959 7776 DDDIIDDIICOHOOHOHHOOOHHIDIII
private theorem c7776_5959 : Covers 5959 7776 := certified 5959 7776 2980 3888 (by decide) (
    CollatzOneOddWords.append (block ⟨5959,7776⟩ ⟨2980,3888⟩ ⟨56505,73728⟩ "DDDIIDDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨5959,7776⟩ ⟨56505,73728⟩ ⟨40229,52488⟩ "OHOOHOHHOO" (by decide +kernel)) (
    block ⟨5959,7776⟩ ⟨40229,52488⟩ ⟨5959,7776⟩ "OHHIDIII" (by decide +kernel))))
private theorem c3888_2071 : Covers 2071 3888 := two 2071 3888 c7776_2071 c7776_5959
-- row 3367 3888 DDDDDIDIICOHOHCOHHOOHHIDIIICOHHHHI
private theorem c3888_3367 : Covers 3367 3888 := certified 3367 3888 2245 2592 (by decide) (
    CollatzOneOddWords.append (block ⟨3367,3888⟩ ⟨2245,2592⟩ ⟨127713,147456⟩ "DDDDDIDIIC" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3367,3888⟩ ⟨127713,147456⟩ ⟨181844,209952⟩ "OHOHCOHHOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨3367,3888⟩ ⟨181844,209952⟩ ⟨40408,46656⟩ "HHIDIIICOH" (by decide +kernel)) (
    block ⟨3367,3888⟩ ⟨40408,46656⟩ ⟨3367,3888⟩ "HHHI" (by decide +kernel)))))
private theorem c1296_775 : Covers 775 1296 := three 775 1296 c3888_775 c3888_2071 c3888_3367
-- row 1207 1296 COHOH
private theorem c1296_1207 : Covers 1207 1296 := certified 1207 1296 715 768 (by decide) (
    block ⟨1207,1296⟩ ⟨715,768⟩ ⟨1207,1296⟩ "COHOH" (by decide +kernel))
private theorem c432_343 : Covers 343 432 := three 343 432 c1296_343 c1296_775 c1296_1207
private theorem c144_55 : Covers 55 144 := three 55 144 c432_55 c432_199 c432_343
-- row 103 432 OOH
private theorem c432_103 : Covers 103 432 := certified 103 432 91 384 (by decide) (
    block ⟨103,432⟩ ⟨91,384⟩ ⟨103,432⟩ "OOH" (by decide +kernel))
-- row 247 432 OOH
private theorem c432_247 : Covers 247 432 := certified 247 432 219 384 (by decide) (
    block ⟨247,432⟩ ⟨219,384⟩ ⟨247,432⟩ "OOH" (by decide +kernel))
-- row 391 432 OOH
private theorem c432_391 : Covers 391 432 := certified 391 432 347 384 (by decide) (
    block ⟨391,432⟩ ⟨347,384⟩ ⟨391,432⟩ "OOH" (by decide +kernel))
private theorem c144_103 : Covers 103 144 := three 103 144 c432_103 c432_247 c432_391
theorem c48_7 : Covers 7 48 := three 7 48 c144_7 c144_55 c144_103
-- row 33343 139968 ODDDDIDIDDDDIICOHOOOOHHHHHHOHHICODDDDIIDDDDIIIIIIDIIIICOHHOHHOHHHHOHOOHHI
private theorem c139968_33343 : Covers 33343 139968 := certified 33343 139968 25007 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨33343,139968⟩ ⟨25007,104976⟩ ⟨2133956,8957952⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33343,139968⟩ ⟨2133956,8957952⟩ ⟨28808405,120932352⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33343,139968⟩ ⟨28808405,120932352⟩ ⟨253199,1062882⟩ "OHHHHHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33343,139968⟩ ⟨253199,1062882⟩ ⟨10803142,45349632⟩ "ICODDDDIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33343,139968⟩ ⟨10803142,45349632⟩ ⟨15174782,63700992⟩ "DDDIIIIIID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33343,139968⟩ ⟨15174782,63700992⟩ ⟨2529130,10616832⟩ "IIIICOHHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨33343,139968⟩ ⟨2529130,10616832⟩ ⟨200060,839808⟩ "HOHHHHOHOO" (by decide +kernel)) (
    block ⟨33343,139968⟩ ⟨200060,839808⟩ ⟨33343,139968⟩ "HHI" (by decide +kernel)))))))))
-- row 79999 139968 ODDDDIDIDDDIICOHOOOHOHHHHOHHIDIIDIIIDDIICOHOOHOOOOHCOHOHHHHIIIII
private theorem c139968_79999 : Covers 79999 139968 := certified 79999 139968 71111 124416 (by decide) (
    CollatzOneOddWords.append (block ⟨79999,139968⟩ ⟨71111,124416⟩ ⟨6068164,10616832⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨79999,139968⟩ ⟨6068164,10616832⟩ ⟨20480053,35831808⟩ "DIICOHOOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨79999,139968⟩ ⟨20480053,35831808⟩ ⟨960002,1679616⟩ "OHHHHOHHID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨79999,139968⟩ ⟨960002,1679616⟩ ⟨449491,786432⟩ "IIDIIIDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨79999,139968⟩ ⟨449491,786432⟩ ⟨5759990,10077696⟩ "COHOOHOOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨79999,139968⟩ ⟨5759990,10077696⟩ ⟨404999,708588⟩ "HCOHOHHHHI" (by decide +kernel)) (
    block ⟨79999,139968⟩ ⟨404999,708588⟩ ⟨79999,139968⟩ "IIII" (by decide +kernel))))))))
-- row 126655 139968 ODDDDIDIDDDDIICOHOOOOHHHHHHOHHIDIDDIDDDDIDIDIIIDIIICOHHHHOHOHOOHHHHH
private theorem c139968_126655 : Covers 126655 139968 := certified 126655 139968 94991 104976 (by decide) (
    CollatzOneOddWords.append (block ⟨126655,139968⟩ ⟨94991,104976⟩ ⟨8105924,8957952⟩ "ODDDDIDIDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨126655,139968⟩ ⟨8105924,8957952⟩ ⟨109429973,120932352⟩ "DDIICOHOOO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨126655,139968⟩ ⟨109429973,120932352⟩ ⟨961787,1062882⟩ "OHHHHHHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨126655,139968⟩ ⟨961787,1062882⟩ ⟨36476624,40310784⟩ "IDIDDIDDDD" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨126655,139968⟩ ⟨36476624,40310784⟩ ⟨17079131,18874368⟩ "IDIDIIIDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨126655,139968⟩ ⟨17079131,18874368⟩ ⟨3602630,3981312⟩ "ICOHHHHOHO" (by decide +kernel)) (
    block ⟨126655,139968⟩ ⟨3602630,3981312⟩ ⟨126655,139968⟩ "HOOHHHHH" (by decide +kernel))))))))
theorem c46656_33343 : Covers 33343 46656 := three 33343 46656 c139968_33343 c139968_79999 c139968_126655
-- row 13215 110592 ODDIDIDDDIICOHOOOHOHHHOHHOHHIDDDIIDIIIII
private theorem c110592_13215 : Covers 13215 110592 := certified 13215 110592 11151 93312 (by decide) (
    CollatzOneOddWords.append (block ⟨13215,110592⟩ ⟨11151,93312⟩ ⟨317189,2654208⟩ "ODDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13215,110592⟩ ⟨317189,2654208⟩ ⟨602164,5038848⟩ "ICOHOOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨13215,110592⟩ ⟨602164,5038848⟩ ⟨28226,236196⟩ "HHOHHOHHID" (by decide +kernel)) (
    block ⟨13215,110592⟩ ⟨28226,236196⟩ ⟨13215,110592⟩ "DDIIDIIIII" (by decide +kernel)))))
-- row 68511 110592 DDDDIIDIIIII
private theorem c110592_68511 : Covers 68511 110592 := certified 68511 110592 36581 59049 (by decide) (
    CollatzOneOddWords.append (block ⟨68511,110592⟩ ⟨36581,59049⟩ ⟨154151,248832⟩ "DDDDIIDIII" (by decide +kernel)) (
    block ⟨68511,110592⟩ ⟨154151,248832⟩ ⟨68511,110592⟩ "II" (by decide +kernel)))
private theorem c55296_13215 : Covers 13215 55296 := two 13215 55296 c110592_13215 c110592_68511
-- row 40863 110592 OODDDDDDIIIDIIDIICOHOHHHHIIII
private theorem c110592_40863 : Covers 40863 110592 := certified 40863 110592 29091 78732 (by decide) (
    CollatzOneOddWords.append (block ⟨40863,110592⟩ ⟨29091,78732⟩ ⟨1861859,5038848⟩ "OODDDDDDII" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨40863,110592⟩ ⟨1861859,5038848⟩ ⟨2206645,5971968⟩ "IDIIDIICOH" (by decide +kernel)) (
    block ⟨40863,110592⟩ ⟨2206645,5971968⟩ ⟨40863,110592⟩ "OHHHHIIII" (by decide +kernel))))
-- row 96159 221184 DDIDDIIDIIIII
private theorem c221184_96159 : Covers 96159 221184 := certified 96159 221184 77015 177147 (by decide) (
    CollatzOneOddWords.append (block ⟨96159,221184⟩ ⟨77015,177147⟩ ⟨324539,746496⟩ "DDIDDIIDII" (by decide +kernel)) (
    block ⟨96159,221184⟩ ⟨324539,746496⟩ ⟨96159,221184⟩ "III" (by decide +kernel)))
-- row 206751 221184 ODDIDIDDDIICOHOOOHOHHHOHHOOHHIDIDDIIDIIIII
private theorem c221184_206751 : Covers 206751 221184 := certified 206751 221184 174447 186624 (by decide) (
    CollatzOneOddWords.append (block ⟨206751,221184⟩ ⟨174447,186624⟩ ⟨4962053,5308416⟩ "ODDIDIDDDI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨206751,221184⟩ ⟨4962053,5308416⟩ ⟨9420148,10077696⟩ "ICOHOOOHOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨206751,221184⟩ ⟨9420148,10077696⟩ ⟨331177,354294⟩ "HHOHHOOHHI" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨206751,221184⟩ ⟨331177,354294⟩ ⟨465191,497664⟩ "DIDDIIDIII" (by decide +kernel)) (
    block ⟨206751,221184⟩ ⟨465191,497664⟩ ⟨206751,221184⟩ "II" (by decide +kernel))))))
private theorem c110592_96159 : Covers 96159 110592 := two 96159 110592 c221184_96159 c221184_206751
private theorem c55296_40863 : Covers 40863 55296 := two 40863 55296 c110592_40863 c110592_96159
private theorem c27648_13215 : Covers 13215 27648 := two 13215 27648 c55296_13215 c55296_40863
-- row 27039 27648 DDDDIDIDIDIDDDIDIICOHOHOOOHOHHOHHHHOOHHIDIIDIIIII
private theorem c27648_27039 : Covers 27039 27648 := certified 27039 27648 25667 26244 (by decide) (
    CollatzOneOddWords.append (block ⟨27039,27648⟩ ⟨25667,26244⟩ ⟨973442,995328⟩ "DDDDIDIDID" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27039,27648⟩ ⟨973442,995328⟩ ⟨13844498,14155776⟩ "IDDDIDIICO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27039,27648⟩ ⟨13844498,14155776⟩ ⟨3285365,3359232⟩ "HOHOOOHOHH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨27039,27648⟩ ⟨3285365,3359232⟩ ⟨115501,118098⟩ "OHHHHOOHHI" (by decide +kernel)) (
    block ⟨27039,27648⟩ ⟨115501,118098⟩ ⟨27039,27648⟩ "DIIDIIIII" (by decide +kernel))))))
theorem c13824_13215 : Covers 13215 13824 := two 13215 13824 c27648_13215 c27648_27039
-- row 663 3888 DDDDIICOHODDIICOHOOHOOHHHHHHIII
theorem c3888_663 : Covers 663 3888 := certified 663 3888 590 3456 (by decide) (
    CollatzOneOddWords.append (block ⟨663,3888⟩ ⟨590,3456⟩ ⟨14159,82944⟩ "DDDDIICOHO" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨663,3888⟩ ⟨14159,82944⟩ ⟨63715,373248⟩ "DDIICOHOOH" (by decide +kernel)) (
    CollatzOneOddWords.append (block ⟨663,3888⟩ ⟨63715,373248⟩ ⟨995,5832⟩ "OOHHHHHHII" (by decide +kernel)) (
    block ⟨663,3888⟩ ⟨995,5832⟩ ⟨663,3888⟩ "I" (by decide +kernel)))))
-- row 2271 3456 OOOHODDIIIII
theorem c3456_2271 : Covers 2271 3456 := certified 2271 3456 1703 2592 (by decide) (
    CollatzOneOddWords.append (block ⟨2271,3456⟩ ⟨1703,2592⟩ ⟨5111,7776⟩ "OOOHODDIII" (by decide +kernel)) (
    block ⟨2271,3456⟩ ⟨5111,7776⟩ ⟨2271,3456⟩ "II" (by decide +kernel)))
-- row 399 432 COHCOHHII
theorem c432_399 : Covers 399 432 := certified 399 432 355 384 (by decide) (
    block ⟨399,432⟩ ⟨355,384⟩ ⟨399,432⟩ "COHCOHHII" (by decide +kernel))
end CollatzOneOddTable
