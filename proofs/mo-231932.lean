import OMAStatements.S_mo_231932

-- Problem: mo-231932
-- Upstream: formal-conjectures statements/mo-231932.lean (declaration OMA.S_mo_231932.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. case on x < p (resp. on b); enc and dec are mutually inverse affine maps.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have h1p : 0 < 1 - p := by linarith
  refine ⟨fun x hx0 hx1 => ?_, fun b u hu0 hu1 => ?_⟩
  · by_cases h : x < p
    · have he : OMA.S_mo_231932.enc p x = (true, x / p) := by simp [OMA.S_mo_231932.enc, h]
      rw [he]
      simp only [OMA.S_mo_231932.dec, if_true]
      refine ⟨div_nonneg hx0 hp.le, by rw [div_lt_one hp]; exact h, by field_simp⟩
    · have he : OMA.S_mo_231932.enc p x = (false, (x - p) / (1 - p)) := by simp [OMA.S_mo_231932.enc, h]
      rw [he]
      simp only [OMA.S_mo_231932.dec, Bool.false_eq_true, if_false]
      refine ⟨div_nonneg (by linarith) h1p.le, by rw [div_lt_one h1p]; linarith, by field_simp; ring⟩
  · cases b
    · have hd : OMA.S_mo_231932.dec p false u = p + (1 - p) * u := by simp [OMA.S_mo_231932.dec]
      rw [hd]
      have hn : ¬ (p + (1 - p) * u < p) := by nlinarith
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [OMA.S_mo_231932.enc, if_neg hn]
      refine Prod.ext rfl ?_
      simp only
      field_simp
      ring
    · have hd : OMA.S_mo_231932.dec p true u = p * u := by simp [OMA.S_mo_231932.dec]
      rw [hd]
      have hl : p * u < p := mul_lt_of_lt_one_right hp hu1
      refine ⟨by positivity, by linarith, ?_⟩
      rw [OMA.S_mo_231932.enc, if_pos hl]
      refine Prod.ext rfl ?_
      simp only
      field_simp
