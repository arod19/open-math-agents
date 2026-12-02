import OMAStatements.S_mo_177045

-- Problem: mo-177045
-- Upstream: formal-conjectures statements/mo-177045.lean (declaration OMA.S_mo_177045.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det != 0 makes all l columns of A restricted to rows r independent; then the k columns h j would be too.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m l k A h hh hnli r
  by_contra hdet
  have hli : LinearIndependent ℂ (fun j : Fin l => fun i : Fin l => A (r i) j) := by
    exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
  apply hnli
  have hli2 : LinearIndependent ℂ ((fun j : Fin l => fun i : Fin l => A (r i) j) ∘ h) := hli.comp h hh
  let T : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ) := LinearMap.funLeft ℂ ℂ r
  refine LinearIndependent.of_comp T ?_
  exact hli2
