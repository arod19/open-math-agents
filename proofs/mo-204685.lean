import OMAStatements.S_mo_204685

-- Problem: mo-204685
-- Upstream: formal-conjectures statements/mo-204685.lean (declaration OMA.S_mo_204685.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The cocycle identity holds entrywise (fin_cases); a coboundary would force two cup products to agree, contradicting one evaluated entry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  refine ⟨fun g h => ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_204685.cocycle]
  · rintro ⟨f, hf⟩
    have e1 := congrFun (congrFun (congrFun (congrFun (hf (1, 0) (0, 1)) 0) 0) 1) 1
    have e2 := congrFun (congrFun (congrFun (congrFun (hf (0, 1) (1, 0)) 0) 0) 1) 1
    simp [OMA.S_mo_204685.cup, OMA.S_mo_204685.cocycle] at e1 e2
    linarith
