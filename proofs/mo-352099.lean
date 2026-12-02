import OMAStatements.S_mo_352099

-- Problem: mo-352099
-- Upstream: formal-conjectures statements/mo-352099.lean (declaration OMA.S_mo_352099.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. r_i = i+1 > 0; the circle C_i contains (r_i, 0), so equal circles force r_i = r_j.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n
  dsimp only
  refine ⟨fun i => by positivity, fun i j hij => ?_, fun i j => by simp⟩
  have hmem : ((i.val : ℝ) + 1, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1) ^ 2} := by
    simp
  simp only at hij
  rw [hij] at hmem
  simp only [Set.mem_setOf_eq] at hmem
  have hpos : (0 : ℝ) ≤ (i.val : ℝ) + 1 := by positivity
  have hpos' : (0 : ℝ) ≤ (j.val : ℝ) + 1 := by positivity
  have : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := by nlinarith [hmem]
  ext
  exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
