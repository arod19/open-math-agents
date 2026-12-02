import OMAStatements.S_mo_232628

-- Problem: mo-232628
-- Upstream: formal-conjectures statements/mo-232628.lean (declaration OMA.S_mo_232628.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. each term f x + ((1-th)s + th t) h x is a convex combination of two terms, each bounded below by its inf.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232628.main := by
  intro X _ f h hb s t θ h0 h1
  unfold OMA.S_mo_232628.dual
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  have a1 : sInf (Set.range fun x => f x + s * h x) ≤ f x + s * h x := csInf_le (hb s) ⟨x, rfl⟩
  have a2 : sInf (Set.range fun x => f x + t * h x) ≤ f x + t * h x := csInf_le (hb t) ⟨x, rfl⟩
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ 1 - θ), mul_le_mul_of_nonneg_left a2 h0]
