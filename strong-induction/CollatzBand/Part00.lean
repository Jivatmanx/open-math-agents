import CollatzNextBand

namespace CollatzNextBandRows
open CollatzCutoff64 CollatzNextBand
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000


def g0_0 : List Row := [⟨432, 4097, "DDDICOOOOOHHIDIIIICOHHOHHIDI"⟩,
  ⟨432, 4100, "DD"⟩,
  ⟨432, 4103, "OOO"⟩,
  ⟨432, 4106, "DDID"⟩]
private theorem cg0_0 : g0_0.all verified=true := by decide +kernel
def g0_1 : List Row := [⟨432, 4109, "CO"⟩,
  ⟨432, 4112, "DD"⟩,
  ⟨432, 4115, "OOHODDII"⟩,
  ⟨432, 4121, "DDDDIDICOOHHICOHHIDDIDIDICOOHHIDICOOHHHHHHIIDI"⟩]
private theorem cg0_1 : g0_1.all verified=true := by decide +kernel
def g0_2 : List Row := [⟨432, 4124, "DD"⟩,
  ⟨432, 4130, "OOO"⟩,
  ⟨432, 4133, "DDDI"⟩,
  ⟨432, 4136, "DD"⟩]
private theorem cg0_2 : g0_2.all verified=true := by decide +kernel
def g0_3 : List Row := [⟨432, 4142, "DDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHID"⟩,
  ⟨432, 4148, "DD"⟩,
  ⟨432, 4154, "DDID"⟩,
  ⟨432, 4157, "OOO"⟩]
private theorem cg0_3 : g0_3.all verified=true := by decide +kernel
def g0_4 : List Row := [⟨432, 4160, "DD"⟩,
  ⟨432, 4163, "CO"⟩,
  ⟨432, 4169, "DDDDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDI"⟩,
  ⟨432, 4172, "DD"⟩]
private theorem cg0_4 : g0_4.all verified=true := by decide +kernel
def g0_5 : List Row := [⟨432, 4178, "COOHHIDID"⟩,
  ⟨432, 4181, "DDDI"⟩,
  ⟨432, 4184, "DD"⟩,
  ⟨432, 4187, "DICOOOOHHIDII"⟩]
private theorem cg0_5 : g0_5.all verified=true := by decide +kernel
def g0_6 : List Row := [⟨432, 4190, "CO"⟩,
  ⟨432, 4196, "DD"⟩,
  ⟨432, 4199, "DDICODDICOOOHHIDIICOHOHHHHIII"⟩,
  ⟨432, 4202, "DDID"⟩]
private theorem cg0_6 : g0_6.all verified=true := by decide +kernel
def g0_7 : List Row := [⟨432, 4205, "ODDI"⟩,
  ⟨432, 4208, "DD"⟩,
  ⟨432, 4211, "OOO"⟩,
  ⟨432, 4214, "DICOOHHID"⟩]
private theorem cg0_7 : g0_7.all verified=true := by decide +kernel
def g0_8 : List Row := [⟨432, 4217, "CO"⟩,
  ⟨432, 4220, "DD"⟩,
  ⟨432, 4226, "DDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHIDID"⟩,
  ⟨432, 4229, "DDDI"⟩]
private theorem cg0_8 : g0_8.all verified=true := by decide +kernel
def g0_9 : List Row := [⟨432, 4232, "DD"⟩,
  ⟨432, 4238, "OOO"⟩,
  ⟨432, 4241, "DICOOOHHIDI"⟩,
  ⟨432, 4244, "DD"⟩]
private theorem cg0_9 : g0_9.all verified=true := by decide +kernel
def g0_10 : List Row := [⟨432, 4250, "DDID"⟩,
  ⟨432, 4253, "ODDI"⟩,
  ⟨432, 4256, "DD"⟩,
  ⟨432, 4259, "OOHODDII"⟩]
private theorem cg0_10 : g0_10.all verified=true := by decide +kernel
def g0_11 : List Row := [⟨432, 4265, "OOO"⟩,
  ⟨432, 4268, "DD"⟩,
  ⟨432, 4271, "CO"⟩,
  ⟨432, 4274, "DDDICOOOOHHIDIIICOHHHHIDID"⟩]
private theorem cg0_11 : g0_11.all verified=true := by decide +kernel
def p0 : List (List Row) := [g0_0,g0_1,g0_2,g0_3,g0_4,g0_5,g0_6,g0_7,g0_8,g0_9,g0_10,g0_11]
theorem v0 : p0.all (fun g => g.all verified)=true := by
  simp only [p0,List.all_cons,List.all_nil,cg0_0,cg0_1,cg0_2,cg0_3,cg0_4,cg0_5,cg0_6,cg0_7,cg0_8,cg0_9,cg0_10,cg0_11,Bool.and_self]
end CollatzNextBandRows
