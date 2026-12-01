import OMAStatements.S_mo_381732

-- Problem: mo-381732
-- Upstream: formal-conjectures statements/mo-381732.lean (declaration OMA.S_mo_381732.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The cone is self-dual on nonnegative products; the two coordinate vectors are orthogonal witnesses.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  refine ⟨fun x y hx hy => Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i), ?_⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_381732.cone; intro i
    by_cases h : i = ⟨0, by omega⟩ <;> simp [Pi.single_apply, h]
  · unfold OMA.S_mo_381732.cone; intro i
    by_cases h : i = ⟨1, by omega⟩ <;> simp [Pi.single_apply, h]
  · simp [OMA.S_mo_381732.dot, Pi.single_apply]
  · simp [OMA.S_mo_381732.dot, Pi.single_apply]
  · simp [OMA.S_mo_381732.dot, Pi.single_apply, hne]
