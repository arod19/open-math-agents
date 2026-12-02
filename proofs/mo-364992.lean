import OMAStatements.S_mo_364992

-- Problem: mo-364992
-- Upstream: formal-conjectures statements/mo-364992.lean (declaration OMA.S_mo_364992.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. subtracting the circle equations gives x = d/2; then y^2 = 1 - d^2/4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hs := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hx, hy⟩ => ?_⟩⟩
  · have hx : x = d / 2 := by
      have : d * (2 * x - d) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    refine ⟨hx, ?_⟩
    have hy2 : y ^ 2 = (Real.sqrt (1 - d ^ 2 / 4)) ^ 2 := by
      rw [hs]; subst hx; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hy2
  · have hy2 : y ^ 2 = 1 - d ^ 2 / 4 := by
      rcases hy with rfl | rfl
      · exact hs
      · rw [neg_sq]; exact hs
    subst hx
    constructor <;> nlinarith [hy2]
