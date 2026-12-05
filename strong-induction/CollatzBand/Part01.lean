import CollatzNextBand

namespace CollatzNextBandRows
open CollatzCutoff64 CollatzNextBand
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000


def g1_0 : List Row := [⟨432, 4277, "DDDI"⟩,
  ⟨432, 4280, "DD"⟩,
  ⟨432, 4286, "DDDICOOOOHHIDIIICOHHHHID"⟩,
  ⟨432, 4292, "DD"⟩]
private theorem cg1_0 : g1_0.all verified=true := by decide +kernel
def g1_1 : List Row := [⟨432, 4298, "CO"⟩,
  ⟨432, 4301, "ODDI"⟩,
  ⟨432, 4304, "DD"⟩,
  ⟨432, 4307, "OOHODDII"⟩]
private theorem cg1_1 : g1_1.all verified=true := by decide +kernel
def g1_2 : List Row := [⟨432, 4310, "DDDIDDDICOOOOHHIDIIICOHHHHICOHHIDDIDICOOHHIDIDICOOHHHHHHIID"⟩,
  ⟨432, 4313, "DDDICOOOOOHHIDIIIICOHHOHHIDI"⟩,
  ⟨432, 4316, "DD"⟩,
  ⟨432, 4319, "OOO"⟩]
private theorem cg1_2 : g1_2.all verified=true := by decide +kernel
def g1_3 : List Row := [⟨432, 4322, "DICOOHHID"⟩,
  ⟨432, 4325, "CO"⟩,
  ⟨432, 4328, "DD"⟩,
  ⟨432, 4331, "DDDDDICOOOOOOOOHHIDIIIIIIICOHHOOOOHHIDIIIIICOHHOOHHIDII"⟩]
private theorem cg1_3 : g1_3.all verified=true := by decide +kernel
def g1_4 : List Row := [⟨432, 4340, "DD"⟩,
  ⟨432, 4346, "OOO"⟩,
  ⟨432, 4349, "ODDI"⟩,
  ⟨432, 4352, "DD"⟩]
private theorem cg1_4 : g1_4.all verified=true := by decide +kernel
def g1_5 : List Row := [⟨432, 4355, "OOHODDII"⟩,
  ⟨432, 4358, "DDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHID"⟩,
  ⟨432, 4361, "DDDDIDIDDICOOOHOHHHHIDDIDICOOHHIDIDICOOHHHHHHIIDI"⟩,
  ⟨432, 4364, "DD"⟩]
private theorem cg1_5 : g1_5.all verified=true := by decide +kernel
def g1_6 : List Row := [⟨432, 4370, "DDDDDICOOOOOOHHIDIIIIICOHHOOHHIDIIICOHHHHIDID"⟩,
  ⟨432, 4373, "OOO"⟩,
  ⟨432, 4376, "DD"⟩,
  ⟨432, 4379, "CO"⟩]
private theorem cg1_6 : g1_6.all verified=true := by decide +kernel
def g1_7 : List Row := [⟨432, 4385, "DDDDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDI"⟩,
  ⟨432, 4388, "DD"⟩,
  ⟨432, 4394, "DDID"⟩,
  ⟨432, 4397, "ODDI"⟩]
private theorem cg1_7 : g1_7.all verified=true := by decide +kernel
def g1_8 : List Row := [⟨432, 4400, "DD"⟩,
  ⟨432, 4403, "OOHODDII"⟩,
  ⟨432, 4406, "CO"⟩,
  ⟨432, 4409, "DDDDIDICOOHHICOHHIDDIDIDICOOHHIDICOOHHHHHHIIDI"⟩]
private theorem cg1_8 : g1_8.all verified=true := by decide +kernel
def g1_9 : List Row := [⟨432, 4412, "DD"⟩,
  ⟨432, 4415, "DDICODDICOOOHHIDIICOHOHHHHIII"⟩,
  ⟨432, 4418, "DDDICOOOOHHIDIIICOHHHHIDID"⟩,
  ⟨432, 4421, "DDDI"⟩]
private theorem cg1_9 : g1_9.all verified=true := by decide +kernel
def g1_10 : List Row := [⟨432, 4424, "DD"⟩,
  ⟨432, 4427, "OOO"⟩,
  ⟨432, 4430, "DICOOHHID"⟩,
  ⟨432, 4433, "CO"⟩]
private theorem cg1_10 : g1_10.all verified=true := by decide +kernel
def g1_11 : List Row := [⟨432, 4436, "DD"⟩,
  ⟨432, 4442, "DDID"⟩,
  ⟨432, 4445, "ODDI"⟩,
  ⟨432, 4448, "DD"⟩]
private theorem cg1_11 : g1_11.all verified=true := by decide +kernel
def p1 : List (List Row) := [g1_0,g1_1,g1_2,g1_3,g1_4,g1_5,g1_6,g1_7,g1_8,g1_9,g1_10,g1_11]
theorem v1 : p1.all (fun g => g.all verified)=true := by
  simp only [p1,List.all_cons,List.all_nil,cg1_0,cg1_1,cg1_2,cg1_3,cg1_4,cg1_5,cg1_6,cg1_7,cg1_8,cg1_9,cg1_10,cg1_11,Bool.and_self]
end CollatzNextBandRows
