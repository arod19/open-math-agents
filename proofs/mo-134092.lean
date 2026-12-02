import OMAStatements.S_mo_134092

-- Problem: mo-134092
-- Upstream: formal-conjectures statements/mo-134092.lean (declaration OMA.S_mo_134092.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. at a coordinate where a_i != b_i, binary values force t in {0,1}.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  intro ι a b x ha hb hx hab
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h; push_neg at h; exact hab (funext h)
    have hti : t = 0 ∨ t = 1 := by
      have e := ht i
      rcases ha i with h1 | h1 <;> rcases hb i with h2 | h2 <;> rcases hx i with h3 | h3 <;>
        rw [h1, h2] at hi <;> rw [h1, h2, h3] at e <;>
        first | (exfalso; exact hi rfl) | (left; linarith) | (right; linarith)
    rcases hti with rfl | rfl
    · left; funext j; rw [ht j]; ring
    · right; funext j; rw [ht j]; ring
  · rintro (rfl | rfl)
    · exact ⟨0, fun i => by ring⟩
    · exact ⟨1, fun i => by ring⟩
