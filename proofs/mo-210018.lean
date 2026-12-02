import OMAStatements.S_mo_210018

-- Problem: mo-210018
-- Upstream: formal-conjectures statements/mo-210018.lean (declaration OMA.S_mo_210018.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. split the indicator sum; each half gives p_i * (sum p) / 2 = p_i / 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210018.main := by
  intro k p hp i
  have e : ∀ x y : Fin k, p x * p y * ((if x = i then 1 else 0) + (if y = i then 1 else 0)) / 2 =
      (if x = i then p x else 0) * p y / 2 + p x * (if y = i then p y else 0) / 2 := by
    intro x y; split_ifs <;> ring
  simp [e, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hp]
