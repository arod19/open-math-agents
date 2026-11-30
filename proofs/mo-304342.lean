import OMAStatements.S_mo_304342

-- Problem: mo-304342
-- Upstream: formal-conjectures statements/mo-304342.lean (declaration OMA.S_mo_304342.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The i-th entry of A x is x i for i < 4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304342.main := by
  intro x
  have e : ∀ i : Fin 4, OMA.S_mo_304342.A.mulVec x i = x (Fin.castLE (by norm_num) i) := by
    intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, OMA.S_mo_304342.A, Fin.sum_univ_succ]
  constructor
  · intro h
    have h' := fun i => (e i).symm.trans (congrFun h i)
    exact ⟨h' 0, h' 1, h' 2, h' 3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    rw [e]
    fin_cases i <;> simpa
