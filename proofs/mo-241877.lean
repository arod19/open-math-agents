import OMAStatements.S_mo_241877

-- Problem: mo-241877
-- Upstream: formal-conjectures statements/mo-241877.lean (declaration OMA.S_mo_241877.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Componentwise: d d = 0 gives D D = 0, the homotopy identity telescopes, and D(x,0) = (dx,0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> ext <;>
    simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH, hd]
