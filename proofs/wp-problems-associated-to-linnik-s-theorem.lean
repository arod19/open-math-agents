import OMAStatements.S_wp_problems_associated_to_linnik_s_theorem

-- Problem: the quadratic least-prime bound for moduli up to 100
-- Upstream: formal-conjectures statements/wp-problems-associated-to-linnik-s-theorem.lean (declaration OMA.S_wp_problems_associated_to_linnik_s_theorem.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A Boolean trial-division test primeB (sound below 101 ^ 2 by Nat.prime_def_le_sqrt) and one Boolean
function checkB that runs the whole finite search; the kernel evaluates checkB = true by decide, and
the theorem reads the witness k off that computation.
-/

namespace OMA.P_wp_problems_associated_to_linnik_s_theorem

/-- A trial-division primality test, enough below 101 ^ 2. -/
def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 101).all (fun m => decide (m < 2) || decide (n < m * m) || n % m != 0)

theorem primeB_sound {n : ℕ} (hn : n < 10201) (h : primeB n = true) : Nat.Prime n := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hmle hdvd => ?_⟩
  have hsq : m * m ≤ n := Nat.le_sqrt.mp hmle
  have hm101 : m < 101 := by nlinarith
  rcases hall m hm101 with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

/-- The whole finite check, run once by the kernel. -/
def checkB : Bool :=
  (List.range 101).all fun d => (List.range d).all fun a =>
    decide (d < 2) || Nat.gcd a d != 1 ||
      (List.range d).any fun k => primeB (a + k * d) && decide (a + k * d < d ^ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem checkB_true : checkB = true := by decide

end OMA.P_wp_problems_associated_to_linnik_s_theorem

theorem OMA.solution : type_of% @OMA.S_wp_problems_associated_to_linnik_s_theorem.main := by
  intro d a hd ha hcop
  have h := OMA.P_wp_problems_associated_to_linnik_s_theorem.checkB_true
  simp only [OMA.P_wp_problems_associated_to_linnik_s_theorem.checkB, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  obtain ((h1 | h1) | ⟨k, hk, hp, hlt⟩) := h d.val d.isLt a.val ha
  · omega
  · exact absurd hcop h1
  · have hd100 : d.val ^ 2 ≤ 100 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact ⟨⟨k, by omega⟩, hk,
      OMA.P_wp_problems_associated_to_linnik_s_theorem.primeB_sound (n := a.val + k * d.val)
        (by omega) hp, hlt⟩
