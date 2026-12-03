import OMAStatements.S_mo_411878

-- Problem: mo-411878
-- Upstream: formal-conjectures statements/mo-411878.lean (declaration OMA.S_mo_411878.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. parity invariant: x+y+n is even along A, x+y+n-a-b is even along B, and a+b is odd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA0 hB0 hA hB
  have iA : ∀ n : ℕ, ((A n).1 + (A n).2 + n) % 2 = 0 := by
    intro n
    induction n with
    | zero => rw [hA0]; simp
    | succ n ih =>
      have h := hA n
      unfold OMA.S_mo_411878.step at h
      rcases h with h | h | h | h <;> rw [h] <;> (try dsimp only) <;> push_cast <;> omega
  have iB : ∀ n : ℕ, ((B n).1 + (B n).2 + n - a - b) % 2 = 0 := by
    intro n
    induction n with
    | zero => rw [hB0]; (try dsimp only); push_cast; omega
    | succ n ih =>
      have h := hB n
      unfold OMA.S_mo_411878.step at h
      rcases h with h | h | h | h <;> rw [h] <;> (try dsimp only) <;> push_cast <;> omega
  intro n hn
  have h1 := iA n
  have h2 := iB n
  rw [hn] at h1
  omega
