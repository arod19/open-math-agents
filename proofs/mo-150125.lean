import OMAStatements.S_mo_150125

-- Problem: mo-150125
-- Upstream: formal-conjectures statements/mo-150125.lean (declaration OMA.S_mo_150125.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Scaling by 2 and 1/2: both are smooth linear maps, inverse to each other, and the norm condition is |2| * ||x||.
-/

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨contDiff_id.const_smul (2 : ℝ), contDiff_id.const_smul (1 / 2 : ℝ), fun x => ?_, fun x => ?_,
    fun x => ?_, fun x => map_smul O (2 : ℝ) x⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_two]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [smul_smul]; norm_num
  · rw [smul_smul]; norm_num
