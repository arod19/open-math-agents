import OMAStatements.S_mo_77777

-- Problem: mo-77777
-- Upstream: formal-conjectures statements/mo-77777.lean (declaration OMA.S_mo_77777.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the map is t -> t^a; iterate by induction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_77777.main := by
  intro a n x _
  have hf : (fun t : ℝ => 1 - (1 - t ^ a) ^ (1 : ℕ)) = fun t => t ^ a := by funext t; ring
  rw [hf]
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← pow_mul, pow_succ]
