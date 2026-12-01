import OMAStatements.S_mo_430750

-- Problem: mo-430750
-- Upstream: formal-conjectures statements/mo-430750.lean (declaration OMA.S_mo_430750.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Quasi-isometry bounds by dist_triangle4 through g(f x) and g(f x'), then linarith.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  intro X Y _ _ f g C D K L hg hK hL
  refine ⟨fun x x' => ?_, fun y => ⟨g y, hL y⟩⟩
  have h1 := dist_triangle4 x (g (f x)) (g (f x')) x'
  have h2 := hK x
  have h3 := hK x'
  have h4 := hg (f x) (f x')
  rw [dist_comm] at h2
  linarith
