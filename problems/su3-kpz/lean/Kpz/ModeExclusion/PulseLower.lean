import Kpz.ModeExclusion.TimeGrid

/-!
# A positive fourth-cumulant signal from one scalar charge

No limit law for the isolated scalar charge is needed. Conservation,
finite second moment and a nonzero static pairing with the quadratic
spin observable suffice. The resulting lower bound is quantitative.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

variable {F : Kernel} {W : Triple H 1 M} {f D : ℝ → ℝ}

def residue (U : ℝ → H →ₗᵢ[ℝ] H) (A : ℝ → H) (F : Kernel) (t N : ℕ) : ℝ :=
  6*selfGrid U A t N - spatial F t N

lemma WhiteBlock.image (ha : WhiteBlock A 1 M) (U : H →ₗᵢ[ℝ] H) :
    WhiteBlock (fun x => U (A x)) 1 M := by
  simpa only [zero_add] using ha.shift U 0

lemma pairGrid_abs (U : ℝ → H →ₗᵢ[ℝ] H) (ha : WhiteBlock A 1 M) (hb : WhiteBlock B 1 M)
    (t : ℝ) (N : ℕ) : |pairGrid U A B t N| ≤ M := by
  simpa only [pulse_iso,pairGrid] using pulse_bound (ha.image (U t)) (hb.image (U 0)) N

namespace BlockField

variable (h : BlockField U W F)
include h

theorem spatial_bound (t N : ℕ) :
    |spatial F t N| ≤ 14*M + 12*M^2 := by
  have hm := W.first.nonnegative
  by_cases ht : t = 0
  · rw [spatial,ite_eq_left ht,abs_zero]
    positivity
  have hp : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  rw [spatial,ite_eq_right ht,h.grid_eq hp,abs_le]
  have h₁ := abs_le.mp (pairGrid_abs U W.second W.second t N)
  have h₂ := abs_le.mp (pairGrid_abs U W.third W.first t N)
  have h₃ := abs_le.mp (pairGrid_abs U W.first W.third t N)
  have h₄ : squareGridAt U W.Z t N ≤ M^2 :=
    squareGrid_bound (W.first.image (U t)) (W.first.image (U 0)) N
  have h₅ : 0 ≤ squareGridAt U W.Z t N := squareGrid_nonneg _ _ _
  constructor <;> linarith [sq_nonneg M]

lemma residue_zero (hs : SpinScale (correlation U W.Z W.Z) f D)
    (hc : Conserved U W.Z) :
    UpperZero (residue U W.Q F) := by
  intro ε hε
  have h₁ := h.first.square_vanish W.first hs (show 0 < ε/24 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₁,
    eventually_gt_atTop 0] with t ht hp
  have hp' : 0 < (t:ℝ) := by exact_mod_cast hp
  obtain ⟨hl,hr⟩ := hc.cubic W.third (pulse_zero h.left h.orthogonal) hp'.le
  filter_upwards [hl.eventually (gt_mem_nhds (show 0 < ε/16 by positivity)),
    hr.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))] with N hN hN'
  rw [residue,selfGrid,spatial,ite_eq_right hp.ne',h.grid_eq hp']
  linarith [ht N]

theorem positive_of_lowerGrid {L : ℝ}
    (hs : SpinScale (correlation U W.Z W.Z) f D) (hc : Conserved U W.Z)
    (hy : LowerGrid L (lagAverage (selfGrid U W.Q))) :
    LowerGrid (6*L) (sumTest F) := by
  have he := (h.residue_zero hs hc).average
    (M:=6*M + (14*M + 12*M^2)) (fun t N => by
      rw [residue,selfGrid]
      have h₁ := (abs_le.mp (h.spatial_bound t N)).1
      have h₂ := (abs_le.mp (pairGrid_abs U W.second W.second t N)).2
      linarith)
  intro a ha
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  have h₀ : b/6 < L := by linarith
  filter_upwards [he (b-a) (sub_pos.mpr hb),hy _ h₀]
    with T he' hT
  filter_upwards [he',hT] with N hr hN
  have hx : lagAverage (residue U W.Q F) T N =
      6*lagAverage (selfGrid U W.Q) T N - sumTest F T N := by
    simp only [lagAverage,residue,sumTest,sum_sub_distrib,← mul_sum]
    ring
  rw [hx] at hr
  linarith

theorem positive {Y : ℕ → H} {c σ : ℝ}
    (hs : SpinScale (correlation U W.Z W.Z) f D) (hc : Conserved U W.Z)
    (hy : Witness U W.Q Y c σ) (hp : 0 < σ) :
    LowerGrid (6*c^2/σ^2) (sumTest F) := by
  rw [mul_div_assoc]
  exact h.positive_of_lowerGrid hs hc (hy.time_lower W.second h.second hp)

theorem upper (hc : Conserved U W.Z) (hq : UpperZero (selfGrid U W.Q)) :
    UpperZero (spatial F) := by
  intro ε hε
  filter_upwards [hq (ε/18) (by positivity),eventually_gt_atTop 0] with t ht hp
  have hp' : 0 < (t:ℝ) := by exact_mod_cast hp
  obtain ⟨hl,hr⟩ := hc.cubic W.third (pulse_zero h.left h.orthogonal) hp'.le
  filter_upwards [ht,hl.eventually (lt_mem_nhds (show -ε/12 < 0 by linarith)),
    hr.eventually (lt_mem_nhds (show -ε/12 < 0 by linarith))] with N hN hN' hN''
  rw [spatial,ite_eq_right hp.ne',h.grid_eq hp']
  rw [selfGrid] at hN
  have hs : 0 ≤ squareGridAt U W.Z t N := squareGrid_nonneg _ _ _
  linarith

end BlockField
end Kpz.ModeExclusion
