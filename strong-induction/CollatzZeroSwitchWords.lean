import CollatzZeroCore

namespace CollatzZeroSwitch
open CollatzStrongInduction CollatzExactDepth
set_option autoImplicit false

private theorem appendWord (a b x y z p q : ℕ)
    (u : landing a x=y ∧ oddCount a x=p) (v : landing b y=z ∧ oddCount b y=q) :
    landing (a+b) x=z ∧ oddCount (a+b) x=p+q := by
  obtain ⟨l,c⟩ := clocks a b x
  rw [u.1,v.1] at l
  rw [u.1,u.2,v.2] at c
  exact ⟨l,c⟩

theorem target_word : landing 21 609597968534=7848332 ∧ oddCount 21 609597968534=3 := by
  have h0 : landing 3 609597968534=685797714602 ∧ oddCount 3 609597968534=2 := by decide +kernel
  have h1 : landing 3 685797714602=257174142976 ∧ oddCount 3 685797714602=1 := by decide +kernel
  have h2 : landing 3 257174142976=32146767872 ∧ oddCount 3 257174142976=0 := by decide +kernel
  have h3 : landing 3 32146767872=4018345984 ∧ oddCount 3 32146767872=0 := by decide +kernel
  have h4 : landing 3 4018345984=502293248 ∧ oddCount 3 4018345984=0 := by decide +kernel
  have h5 : landing 3 502293248=62786656 ∧ oddCount 3 502293248=0 := by decide +kernel
  have h6 : landing 3 62786656=7848332 ∧ oddCount 3 62786656=0 := by decide +kernel
  exact (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ h0 h1) h2) h3) h4) h5) h6)

theorem source_word : landing 24 3058833=7848332 ∧ oddCount 24 3058833=16 := by
  have h0 : landing 3 3058833=3441188 ∧ oddCount 3 3058833=2 := by decide +kernel
  have h1 : landing 3 3441188=1290446 ∧ oddCount 3 3441188=1 := by decide +kernel
  have h2 : landing 3 1290446=1451753 ∧ oddCount 3 1290446=2 := by decide +kernel
  have h3 : landing 3 1451753=1633223 ∧ oddCount 3 1451753=2 := by decide +kernel
  have h4 : landing 3 1633223=5512130 ∧ oddCount 3 1633223=3 := by decide +kernel
  have h5 : landing 3 5512130=2067049 ∧ oddCount 3 5512130=1 := by decide +kernel
  have h6 : landing 3 2067049=2325431 ∧ oddCount 3 2067049=2 := by decide +kernel
  have h7 : landing 3 2325431=7848332 ∧ oddCount 3 2325431=3 := by decide +kernel
  exact (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ (appendWord _ _ _ _ _ _ _ h0 h1) h2) h3) h4) h5) h6) h7)
end CollatzZeroSwitch
