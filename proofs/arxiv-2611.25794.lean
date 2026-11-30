import OMAStatements.S_arxiv_2611_25794

-- Problem: arxiv-2611.25794
-- Upstream: formal-conjectures statements/arxiv-2611.25794.lean (declaration OMA.S_arxiv_2611_25794.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. for 0 < k < n, n times C(n-1,k-1) = k times C(n,k), so gcd 1 would force n to divide k; hence count n = 2.
-/

namespace OMA.P_arxiv_2611_25794

theorem not_coprime_mid {m j : ℕ} (hj : j + 1 < m + 1) :
    Nat.gcd (m + 1) (Nat.choose (m + 1) (j + 1)) ≠ 1 := by
  intro h
  have he : (m + 1) * Nat.choose m j = Nat.choose (m + 1) (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq m j
  have hd : m + 1 ∣ Nat.choose (m + 1) (j + 1) * (j + 1) := ⟨Nat.choose m j, he.symm⟩
  have hd' : m + 1 ∣ j + 1 := Nat.Coprime.dvd_of_dvd_mul_left h hd
  have := Nat.le_of_dvd (Nat.succ_pos j) hd'
  omega

theorem count_eq (n : ℕ) (hn : 1 ≤ n) : OMA.S_arxiv_2611_25794.count n = 2 := by
  unfold OMA.S_arxiv_2611_25794.count
  have hset : (Finset.Icc 0 n).filter (fun k => Nat.gcd n (Nat.choose n k) = 1) = {0, n} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hk⟩, hg⟩
      by_contra hne
      push Not at hne
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact not_coprime_mid (by omega) hg
    · rintro (rfl | rfl)
      · simp
      · simp
  rw [hset, Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

end OMA.P_arxiv_2611_25794

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25794.main := by
  intro x _
  unfold OMA.S_arxiv_2611_25794.total
  rw [Finset.sum_congr rfl (fun n hn => OMA.P_arxiv_2611_25794.count_eq n (Finset.mem_Icc.mp hn).1)]
  simp [Nat.card_Icc, mul_comm]
