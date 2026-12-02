import OMAStatements.S_mo_354045

-- Problem: mo-354045
-- Upstream: formal-conjectures statements/mo-354045.lean (declaration OMA.S_mo_354045.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. trunc keeps i <= n; the indicator of n+1 is a nonzero vector killed by trunc.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354045.main := by
  intro n
  refine ⟨fun v i hi => by simp [OMA.S_mo_354045.trunc, hi],
    ⟨fun i => if i = n + 1 then 1 else 0, ?_, ?_⟩⟩
  · intro h
    have := congrFun h (n + 1)
    simp at this
  · funext i
    simp only [OMA.S_mo_354045.trunc, Pi.zero_apply]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
