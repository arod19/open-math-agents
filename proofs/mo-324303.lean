import OMAStatements.S_mo_324303

-- Problem: mo-324303
-- Upstream: formal-conjectures statements/mo-324303.lean (declaration OMA.S_mo_324303.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |y + w| <= |y| + 1/2 < 1; translation has identity derivative; at y = 0 the two prescriptions force w = 0, but |w| = 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  dsimp only
  have hw : ‖(EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2 := by
    first | (rw [PiLp.norm_single]; norm_num) | (simp [PiLp.norm_single]; norm_num) | simp [PiLp.norm_single]
  refine ⟨fun y hy => ?_, fun y => ?_, ?_⟩
  · exact lt_of_le_of_lt (norm_add_le _ _) (by rw [hw]; linarith)
  · exact (hasFDerivAt_id y).add_const _
  · rintro ⟨φ, h1, h2⟩
    have ha := h1 0 (by norm_num)
    have hb := h2 0 (by norm_num)
    rw [ha, zero_add] at hb
    rw [← hb, norm_zero] at hw
    norm_num at hw
