import OMAStatements.S_arxiv_2611_16990

-- Problem: arxiv-2611.16990
-- Upstream: formal-conjectures statements/arxiv-2611.16990.lean (declaration OMA.S_arxiv_2611_16990.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. intermediate value theorem for existence; P is strictly decreasing on [0, 1/4] for uniqueness.
-/

namespace OMA.P_arxiv_2611_16990

theorem anti (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1 / 4) :
    OMA.S_arxiv_2611_16990.P v < OMA.S_arxiv_2611_16990.P u := by
  simp only [OMA.S_arxiv_2611_16990.P]
  have hu4 : u ≤ 1 / 4 := by linarith
  have hv0 : 0 ≤ v := by linarith
  have h1 : u * u ≤ 1 / 16 := by nlinarith
  have h2 : u * v ≤ 1 / 16 := by nlinarith
  have h3 : v * v ≤ 1 / 16 := by nlinarith
  have h4 : 0 ≤ (u + v) * (u ^ 2 + v ^ 2) := by positivity
  have hb : 0 < 1585 + 336 * (u + v) - 1008 * (u * u + u * v + v * v) + 512 * ((u + v) * (u ^ 2 + v ^ 2)) := by
    nlinarith
  have hd : (397 - 1585 * u - 336 * u ^ 2 + 1008 * u ^ 3 - 512 * u ^ 4) -
      (397 - 1585 * v - 336 * v ^ 2 + 1008 * v ^ 3 - 512 * v ^ 4) =
      (v - u) * (1585 + 336 * (u + v) - 1008 * (u * u + u * v + v * v) + 512 * ((u + v) * (u ^ 2 + v ^ 2))) := by
    ring
  nlinarith [mul_pos (sub_pos.mpr huv) hb]

end OMA.P_arxiv_2611_16990

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_16990.main := by
  have hcont : Continuous OMA.S_arxiv_2611_16990.P := by
    unfold OMA.S_arxiv_2611_16990.P
    fun_prop
  obtain ⟨u, hu, hPu⟩ : (0 : ℝ) ∈ OMA.S_arxiv_2611_16990.P '' Set.Ioo 0 (1 / 4) := by
    apply intermediate_value_Ioo' (by norm_num) hcont.continuousOn
    constructor <;> norm_num [OMA.S_arxiv_2611_16990.P]
  refine ⟨u, ⟨hu, hPu⟩, ?_⟩
  rintro v ⟨hv, hPv⟩
  rcases lt_trichotomy v u with h | h | h
  · have := OMA.P_arxiv_2611_16990.anti v u hv.1.le h hu.2.le
    linarith
  · exact h
  · have := OMA.P_arxiv_2611_16990.anti u v hu.1.le h hv.2.le
    linarith
