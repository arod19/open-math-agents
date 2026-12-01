import OMAStatements.S_mo_219550

-- Problem: mo-219550
-- Upstream: formal-conjectures statements/mo-219550.lean (declaration OMA.S_mo_219550.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. If 3 does not divide d, 3 divides 5 + d or 7 + d.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨fun d hd h5 h7 => ?_, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨k, hk⟩ := hd
  have h3 : d % 3 = 0 := by
    rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h
    · exact h
    · have := h5.eq_one_or_self_of_dvd 3 (by omega)
      omega
    · have := h7.eq_one_or_self_of_dvd 3 (by omega)
      omega
  omega
