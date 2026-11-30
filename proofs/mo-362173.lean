import OMAStatements.S_mo_362173

-- Problem: mo-362173
-- Upstream: formal-conjectures statements/mo-362173.lean (declaration OMA.S_mo_362173.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the (0,2) entries differ by ay - xb; the rest agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  constructor
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three] at h02
    linear_combination h02
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_362173.U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | linear_combination h | ring1
