import CollatzNextBand

namespace CollatzNextBandRows
open CollatzCutoff64 CollatzNextBand
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000


def g2_0 : List Row := [⟨432, 4451, "OOHODDII"⟩,
  ⟨432, 4454, "OOO"⟩,
  ⟨432, 4457, "DICOOOHHIDI"⟩,
  ⟨432, 4460, "DD"⟩]
private theorem cg2_0 : g2_0.all verified=true := by decide +kernel
def g2_1 : List Row := [⟨432, 4466, "COOHHIDID"⟩,
  ⟨432, 4469, "DDDI"⟩,
  ⟨432, 4472, "DD"⟩,
  ⟨432, 4475, "DDDICOOOOOOHHIDIIIIICOHHOOHHIDII"⟩]
private theorem cg2_1 : g2_1.all verified=true := by decide +kernel
def g2_2 : List Row := [⟨432, 4481, "OOO"⟩,
  ⟨432, 4484, "DD"⟩,
  ⟨432, 4487, "CO"⟩,
  ⟨432, 4490, "DDID"⟩]
private theorem cg2_2 : g2_2.all verified=true := by decide +kernel
def g2_3 : List Row := [⟨432, 4493, "ODDI"⟩,
  ⟨432, 4496, "DD"⟩,
  ⟨432, 4499, "OOHODDII"⟩,
  ⟨432, 4502, "DDDICOOOOHHIDIIICOHHHHID"⟩]
private theorem cg2_3 : g2_3.all verified=true := by decide +kernel
def g2_4 : List Row := [⟨432, 4505, "DDDDIDIICOHOHCOHHIDDIDICOOHHIDIDICOOHHHHHHIIDI"⟩,
  ⟨432, 4508, "DD"⟩,
  ⟨432, 4514, "CO"⟩,
  ⟨432, 4517, "DDDI"⟩]
private theorem cg2_4 : g2_4.all verified=true := by decide +kernel
def g2_5 : List Row := [⟨432, 4520, "DD"⟩,
  ⟨432, 4526, "DDDIDDDICOOOOHHIDIIICOHHHHICOHHIDDIDICOOHHIDIDICOOHHHHHHIID"⟩,
  ⟨864, 4118, "DDDDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDIID"⟩,
  ⟨864, 4550, "DDIID"⟩]
private theorem cg2_5 : g2_5.all verified=true := by decide +kernel
def g2_6 : List Row := [⟨1296, 4991, "DDDDIDICOOHHICOHHIDDIDICOOHHICOHOHHHHIII"⟩,
  ⟨1296, 4139, "COO"⟩,
  ⟨1296, 5003, "DDICODDICOOOHHIDIICOHOHHHHII"⟩,
  ⟨864, 4145, "DDIDI"⟩]
private theorem cg2_6 : g2_6.all verified=true := by decide +kernel
def g2_7 : List Row := [⟨864, 4577, "CODDIDIDDICOOOHOHHHHHHIDIDI"⟩,
  ⟨864, 4151, "OOOHODDIII"⟩,
  ⟨864, 4583, "DDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIII"⟩,
  ⟨864, 4166, "DDIID"⟩]
private theorem cg2_7 : g2_7.all verified=true := by decide +kernel
def g2_8 : List Row := [⟨864, 4598, "DDDICOOOOOHHIDIIIICOHHOHHIDIID"⟩,
  ⟨864, 4193, "DIDDDIDICOOHHICOHHHHIDIDI"⟩,
  ⟨864, 4625, "DDIDI"⟩,
  ⟨1296, 4223, "OODDDDICOOOOOHHIDIIIICOHHIDDIDIDIIICOHHHHHHHO"⟩]
private theorem cg2_8 : g2_8.all verified=true := by decide +kernel
def g2_9 : List Row := [⟨1296, 5087, "COHO"⟩,
  ⟨1296, 4679, "DDICODDICOOOHHIDIICOHOHHHHII"⟩,
  ⟨1296, 5111, "COO"⟩,
  ⟨864, 4262, "DDIID"⟩]
private theorem cg2_9 : g2_9.all verified=true := by decide +kernel
def g2_10 : List Row := [⟨864, 4694, "DDDDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDIIIICOHHOHHIDIID"⟩,
  ⟨1296, 4283, "DDDICOOOOOOOHHIDIIIIIICOHHOOOHHIDII"⟩,
  ⟨1296, 4715, "DDDDDICOOOOOOOOOHHIDIIIIIIIICOHHOOOOOHHIDIIIIIICOHHOOOHHIDII"⟩,
  ⟨1296, 5147, "COOOOOHHIDII"⟩]
private theorem cg2_10 : g2_10.all verified=true := by decide +kernel
def g2_11 : List Row := [⟨864, 4289, "CODDIDIICOHOHCOHHHHIDIDI"⟩,
  ⟨864, 4721, "DDIDI"⟩,
  ⟨864, 4295, "DICOOOOOHHIDIII"⟩,
  ⟨864, 4727, "OOOHODDIII"⟩]
private theorem cg2_11 : g2_11.all verified=true := by decide +kernel
def p2 : List (List Row) := [g2_0,g2_1,g2_2,g2_3,g2_4,g2_5,g2_6,g2_7,g2_8,g2_9,g2_10,g2_11]
theorem v2 : p2.all (fun g => g.all verified)=true := by
  simp only [p2,List.all_cons,List.all_nil,cg2_0,cg2_1,cg2_2,cg2_3,cg2_4,cg2_5,cg2_6,cg2_7,cg2_8,cg2_9,cg2_10,cg2_11,Bool.and_self]
end CollatzNextBandRows
