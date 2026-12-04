import OMAStatements.S_mo_280601

-- Problem: mo-280601
-- Upstream: formal-conjectures statements/mo-280601.lean (declaration OMA.S_mo_280601.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. all entries are +-1/s with 1/s^2 = 1/3; finite case check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs hs3
  have hu : s⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, hs3]; norm_num
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rcases i with ⟨_ | _, _ | _⟩ <;> simp [OMA.S_mo_280601.p, Fin.sum_univ_three] <;> (try ring_nf) <;>
      linarith [hu]
  · rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
      simp [OMA.S_mo_280601.p, Fin.sum_univ_three] at hij ⊢ <;> (try ring_nf) <;> linarith [hu]
