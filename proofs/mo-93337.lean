import OMAStatements.S_mo_93337

-- Problem: mo-93337
-- Upstream: formal-conjectures statements/mo-93337.lean (declaration OMA.S_mo_93337.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (ad)^2 + (ab)^2 = ad(ad+bc) + ab(ab-cd) = 0, so ad = 0 and bc = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d h1 h2
  have h3 : (a * d) ^ 2 + (a * b) ^ 2 = 0 := by linear_combination (a * d) * h2 + (a * b) * h1
  have h4 : (a * d) ^ 2 = 0 := by nlinarith [sq_nonneg (a * d), sq_nonneg (a * b)]
  have h5 : a * d = 0 := pow_eq_zero_iff two_ne_zero |>.mp h4
  linarith
