import OMAStatements.S_mo_46692

-- Problem: mo-46692
-- Upstream: formal-conjectures statements/mo-46692.lean (declaration OMA.S_mo_46692.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Derivatives of (t^2 + c)/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_46692.main := by
  intro x y
  have hd1 : ∀ c t : ℝ, HasDerivAt (fun s : ℝ => (s ^ 2 + c) / 2) t t := fun c t =>
    (((hasDerivAt_pow 2 t).add_const c).div_const 2).congr_deriv (by first | ring | (simp; ring) | simp)
  have hd2 : ∀ c t : ℝ, HasDerivAt (fun s : ℝ => (c + s ^ 2) / 2) t t := fun c t =>
    (((hasDerivAt_pow 2 t).const_add c).div_const 2).congr_deriv (by first | ring | (simp; ring) | simp)
  have e1 : deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2) = fun z => z := funext fun z => (hd1 _ z).deriv
  have e2 : deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2) = fun z => z := funext fun z => (hd2 _ z).deriv
  refine ⟨(hd1 _ x).deriv, (hd2 _ y).deriv, ?_, ?_⟩
  · show deriv (deriv (fun t : ℝ => (t ^ 2 + y ^ 2) / 2)) x = 1
    rw [e1, deriv_id'']
  · show deriv (deriv (fun t : ℝ => (x ^ 2 + t ^ 2) / 2)) y = 1
    rw [e2, deriv_id'']
