import OMAStatements.S_mo_236562

-- Problem: mo-236562
-- Upstream: formal-conjectures statements/mo-236562.lean (declaration OMA.S_mo_236562.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. F(-t) undoes F t and fixes C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hC p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have : p = F (-t) c := by rw [← ht, ← hadd, neg_add_cancel, h0]
    rw [this, hC c hc]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
