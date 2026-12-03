import OMAStatements.S_mo_141603

-- Problem: mo-141603
-- Upstream: formal-conjectures statements/mo-141603.lean (declaration OMA.S_mo_141603.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. F 1 = sin (2 pi) = 0; F is a sum of entire functions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨?_, ?_, ?_, zero_ne_one⟩
  · unfold OMA.S_mo_141603.F
    fun_prop
  · simp [OMA.S_mo_141603.F]
  · simp [OMA.S_mo_141603.F, Complex.sin_two_pi]
