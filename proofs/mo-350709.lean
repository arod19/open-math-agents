import OMAStatements.S_mo_350709

-- Problem: mo-350709
-- Upstream: formal-conjectures statements/mo-350709.lean (declaration OMA.S_mo_350709.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. mu - a = (b-a) c^2 and b - mu = (b-a) s^2 using c^2+s^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro a b c s hab h
  dsimp only
  have e1 : a * s ^ 2 + b * c ^ 2 - a = (b - a) * c ^ 2 := by linear_combination a * h
  have e2 : b - (a * s ^ 2 + b * c ^ 2) = (b - a) * s ^ 2 := by linear_combination (-b) * h
  have p1 := mul_nonneg (sub_nonneg.2 hab) (sq_nonneg c)
  have p2 := mul_nonneg (sub_nonneg.2 hab) (sq_nonneg s)
  refine ⟨by linarith, by linarith, by linear_combination b * h, by linear_combination (-a) * h⟩
