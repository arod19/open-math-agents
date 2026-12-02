import OMAStatements.S_mo_429175

-- Problem: mo-429175
-- Upstream: formal-conjectures statements/mo-429175.lean (declaration OMA.S_mo_429175.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. if B has an isotropic vector take (u,v) = (0,-1); else e_0 gives B00 != 0 and (u,v) = (B00, A00).
-/

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  by_cases hB : ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, x i * (B i j : ℚ) * x j) = 0
  · obtain ⟨x, hx, h⟩ := hB
    refine ⟨0, -1, Or.inr (by norm_num), x, hx, ?_⟩
    simpa using h
  · push_neg at hB
    let e : Fin 3 → ℚ := Pi.single 0 1
    have he : e ≠ 0 := by
      intro h; have := congrFun h 0; simp [e] at this
    have hq : (∑ i : Fin 3, ∑ j : Fin 3, e i * (B i j : ℚ) * e j) = (B 0 0 : ℚ) := by
      simp [e, Pi.single_apply, Fin.sum_univ_three]
    have hb : (B 0 0 : ℚ) ≠ 0 := hq ▸ hB e he
    have ha : (∑ i : Fin 3, ∑ j : Fin 3, e i * (A i j : ℚ) * e j) = (A 0 0 : ℚ) := by
      simp [e, Pi.single_apply, Fin.sum_univ_three]
    refine ⟨B 0 0, A 0 0, Or.inl (by exact_mod_cast hb), e, he, ?_⟩
    simp [e, Pi.single_apply, Fin.sum_univ_three]
    ring
