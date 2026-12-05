import CollatzNextBand

namespace CollatzNextBandRows
open CollatzCutoff64 CollatzNextBand
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000


def g4_0 : List Row := [⟨3888, 4955, "DDIDIDDICOOOHOHHHHI"⟩,
  ⟨3888, 6251, "DDIDIICOHOHCOHHI"⟩,
  ⟨11664, 5867, "DDDDDDDDIIDIDIIICOHHHHHHOHCOHH"⟩,
  ⟨11664, 9755, "COOHCOHH"⟩]
private theorem cg4_0 : g4_0.all verified=true := by decide +kernel
def g4_1 : List Row := [⟨11664, 13643, "DDDDIDIICOHOHCOHHIDDIDICOOHHICOHOHHHHII"⟩,
  ⟨5184, 6767, "COOOOOOOHHIDIIII"⟩,
  ⟨5184, 8495, "DDDICOOOOOOOOOHHIDIIIIIIIICOHHOOOOOHHIDIIII"⟩,
  ⟨7776, 4607, "DDDIDDDICOOOOHHICOHOHHHHIII"⟩]
private theorem cg4_1 : g4_1.all verified=true := by decide +kernel
def g4_2 : List Row := [⟨7776, 7199, "OOOHOO"⟩,
  ⟨7776, 6335, "ODDDDIDIDDICOOOHOHHHHIDDIDIDIIICOHHHHHHHOO"⟩,
  ⟨7776, 11519, "COHOO"⟩,
  ⟨11664, 7247, "COOOOOHHIDIIIIDICOOHOOHH"⟩]
private theorem cg4_2 : g4_2.all verified=true := by decide +kernel
def g4_3 : List Row := [⟨11664, 11135, "DDIDICOOHHOHHIDDDIDICOOHHICOHHHHIDIDIIIIDDDICOOOOHCOHHOHHIDIDDIDDIIDIIICOHHHHOOHHOHH"⟩,
  ⟨3456, 6395, "DDDDIDICOOHHICOHHOHHIDIIDII"⟩,
  ⟨11664, 6839, "COOHCOHH"⟩,
  ⟨11664, 10727, "DDDDIDIICOHCOOHCOHOHHHHIII"⟩]
private theorem cg4_3 : g4_3.all verified=true := by decide +kernel
def g4_4 : List Row := [⟨11664, 14615, "OODDDDDDIIDIDIIICOHHHHHHOHCOHH"⟩,
  ⟨11664, 12974, "DDDDIIIDICOOHCOHHHHOHHID"⟩,
  ⟨11664, 7790, "OODDDDICOOOOOHHIDIIIICOHHOHHHOHH"⟩,
  ⟨11664, 11678, "DDDDIIIDDICOOOHHICOHHHHOHHID"⟩]
private theorem cg4_4 : g4_4.all verified=true := by decide +kernel
def g4_5 : List Row := [⟨11664, 15566, "DDIDIIDDICOOOHHHOHH"⟩,
  ⟨7776, 4775, "DDDDDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHICOHHI"⟩,
  ⟨7776, 7367, "DDICOOOHHICOHHI"⟩,
  ⟨7776, 9959, "DDDDICOOOOOHHIDIIIICOHHOHHICOHHI"⟩]
private theorem cg4_5 : g4_5.all verified=true := by decide +kernel
def g4_6 : List Row := [⟨7776, 6503, "DICOOHCOHHI"⟩,
  ⟨7776, 9095, "DDDDIDIICOHOHCOHHIDDIDICOOHHICOHOHHHHIII"⟩,
  ⟨7776, 11687, "DDDDIDIDDICOOOHOHHHHIDDIDICOOHHICOHOHHHHIII"⟩,
  ⟨11664, 4895, "DDDDIDIICOHCOOHCOHOHHHHIII"⟩]
private theorem cg4_6 : g4_6.all verified=true := by decide +kernel
def g4_7 : List Row := [⟨11664, 8783, "OODDDDDDIIDIDIIICOHHHHHHOHCOHH"⟩,
  ⟨11664, 12671, "COOHCOHH"⟩,
  ⟨7776, 7070, "DDDICOOOOHCOHHOHHIDIDDIDDIIDIIICOHHHHOOHHOHHID"⟩,
  ⟨7776, 9662, "DICOOHOOHHID"⟩]
private theorem cg4_7 : g4_7.all verified=true := by decide +kernel
def g4_8 : List Row := [⟨11664, 7547, "DDIDIIDDICOOOHHHOHH"⟩,
  ⟨11664, 11435, "DDDDIIIDDDDICOOOOOHHOHHHHHHII"⟩,
  ⟨11664, 15323, "DDIDIDDDDIDICOOHHOOOHHHHHHI"⟩,
  ⟨15552, 10223, "ODDDDIDIDDICOOOHOHHHHIDDIDIDIIICOHHHHHHHOO"⟩]
private theorem cg4_8 : g4_8.all verified=true := by decide +kernel
def g4_9 : List Row := [⟨15552, 15407, "COHOO"⟩,
  ⟨23328, 9791, "DDDIDIICOHOHCOHHIDDIDICOOHHIDIDICOOHHHHHH"⟩,
  ⟨23328, 17567, "ODDDDDDIIDIDIIICOHHHHHHOHOO"⟩,
  ⟨23328, 25343, "COOHOO"⟩]
private theorem cg4_9 : g4_9.all verified=true := by decide +kernel
def g4_10 : List Row := [⟨23328, 8927, "ODDDDICOOOOOHHICOHOHHHHIII"⟩,
  ⟨15552, 4655, "DDIDIDIIIDDICOOOHHICOHHOOOOHHIDIIII"⟩,
  ⟨15552, 12431, "OOOOHODDIIII"⟩,
  ⟨23328, 8543, "OOODDDDICOOOOOHHIDIIIICOHHOHHIDIIDIIDDDIDIIDIICOHOHHHHHOOHH"⟩]
private theorem cg4_10 : g4_10.all verified=true := by decide +kernel
def g4_11 : List Row := [⟨6912, 4667, "DDDIIDII"⟩,
  ⟨10368, 8987, "DDDDIDDDICOOOOHHOHOOHHHHHHIDDDDIDIIDIIIICOHHOHHICOHHI"⟩,
  ⟨6912, 7259, "DDDDIDICOOHHICOHHOOHHIDIIIDII"⟩,
  ⟨34992, 5198, "DDDDIIIDDDIDICOOHHOOHHICOHHHHOHHID"⟩]
private theorem cg4_11 : g4_11.all verified=true := by decide +kernel
def p4 : List (List Row) := [g4_0,g4_1,g4_2,g4_3,g4_4,g4_5,g4_6,g4_7,g4_8,g4_9,g4_10,g4_11]
theorem v4 : p4.all (fun g => g.all verified)=true := by
  simp only [p4,List.all_cons,List.all_nil,cg4_0,cg4_1,cg4_2,cg4_3,cg4_4,cg4_5,cg4_6,cg4_7,cg4_8,cg4_9,cg4_10,cg4_11,Bool.and_self]
end CollatzNextBandRows
