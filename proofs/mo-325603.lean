import OMAStatements.S_mo_325603

-- Problem: mo-325603
-- Upstream: formal-conjectures statements/mo-325603.lean (declaration OMA.S_mo_325603.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. CHSH: each term a0(b0+b1) + a1(b0-b1) is at most |b0+b1| + |b0-b1| <= 2 in absolute value; average with weights w.
-/

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro Ω _ w a₀ a₁ b₀ b₁ hw hsum hb
  have hE : ∀ i, |a₀ i * b₀ i + a₀ i * b₁ i + a₁ i * b₀ i - a₁ i * b₁ i| ≤ 2 := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := hb i
    have e : a₀ i * b₀ i + a₀ i * b₁ i + a₁ i * b₀ i - a₁ i * b₁ i =
        a₀ i * (b₀ i + b₁ i) + a₁ i * (b₀ i - b₁ i) := by ring
    have k1 : |a₀ i * (b₀ i + b₁ i)| ≤ |b₀ i + b₁ i| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    have k2 : |a₁ i * (b₀ i - b₁ i)| ≤ |b₀ i - b₁ i| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h2
    have k3 : |b₀ i + b₁ i| + |b₀ i - b₁ i| ≤ 2 := by
      rw [abs_le] at h3 h4
      rcases abs_cases (b₀ i + b₁ i) with ⟨p, _⟩ | ⟨p, _⟩ <;>
      rcases abs_cases (b₀ i - b₁ i) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [p, q] <;> linarith
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  calc |∑ i, w i * (a₀ i * b₀ i + a₀ i * b₁ i + a₁ i * b₀ i - a₁ i * b₁ i)|
      ≤ ∑ i, |w i * (a₀ i * b₀ i + a₀ i * b₁ i + a₁ i * b₀ i - a₁ i * b₁ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * 2 := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hw i)]; exact mul_le_mul_of_nonneg_left (hE i) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, hsum, one_mul]
