import OMAStatements.S_mo_250304

-- Problem: mo-250304
-- Upstream: formal-conjectures statements/mo-250304.lean (declaration OMA.S_mo_250304.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Bessel's inequality for each v_j, which has norm 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun j _ => ?_)).trans (by simp)
  have h := hu.sum_inner_products_le (x := v j) (s := Finset.univ)
  rwa [hv.1 j, one_pow] at h
