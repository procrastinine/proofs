import Kpz.Profile.WavePairRecovery

/-!
# The averaged decay rate on a bounded interval of rapidities

The adjoint estimate is uniform over the entire closed strip. Testing
the transported charge from the left preserves this estimate and
allows the test vector to depend on all the rapidities in the interval.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Smear

open Real Set

variable {a b B η : ℝ}

open Scatter

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {i : RowIndex d} {M ρ : ℝ}

structure Rate (q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (M B ρ : ℝ) : Prop where
  size : ∀ (u t : ℝ) (_hu : |u| ≤ M) (ht : |t| ≤ 1), ‖pairedCut q i u t ht‖ ≤ B
  decay : ∀ (u t : ℝ) (_hu : |u| ≤ M) (ht : |t| ≤ 1) (x : Hs d),
    x ∈ HL (Iic 0) → ∀ l : ℕ, ‖⟪averaged x l,pairedCut q i u t ht⟫_ℂ‖ ≤
      ‖x‖ * (B/(1+ρ)^l)

lemma Rate.mono {D : ℝ} (h : Rate q i M B ρ) (hρ : 0 < ρ) (hb : B ≤ D) :
    Rate q i M D ρ := by
  refine ⟨fun u t hu ht => (h.size u t hu ht).trans hb,?_⟩
  intro u t hu ht x hx l
  refine (h.decay u t hu ht x hx l).trans ?_
  gcongr

lemma exp_geometric {u s c : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (hu : |u| ≤ M) (l : ℕ) :
    exp (-(l:ℝ) * c/(s+|u|)^2) ≤ 1 / (1+c/(s+M)^2)^l := by
  have hs' : 0 < s := by linarith
  have hm : 0 ≤ M := (abs_nonneg _).trans hu
  rw [show -(l:ℝ)*c/(s+|u|)^2 = -((l:ℝ)*(c/(s+|u|)^2)) by ring,
    exp_neg,exp_nat_mul,one_div]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm]
  gcongr

open scoped Matrix.Norms.L2Operator in
theorem rates (htq : trace q = 0) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ (i : RowIndex d) (M : ℝ), 1 ≤ M →
      let s := (i.2:ℝ)+1
      Rate q i M (C*s) (c/(s+M)^2) := by
  obtain ⟨A,c,hA,hc,hg⟩ := paired_gap d
  refine ⟨1+A*‖q‖,min 1 c,by simp [mul_nonneg hA.le (norm_nonneg q)],by positivity,
    min_le_left _ _,?_⟩
  intro i M hM s
  have hs : 1 ≤ s := by unfold s; simp
  have hs' : 0 < s := by linarith
  let R := exteriorRectangle (row_height i) (i.2+1)
  have h (u t : ℝ) (hu : |u| ≤ M) (ht : |t| ≤ 1) (l : ℕ) :
      let G := R.pairedAsGate (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht
      normalizedHS ((averageChannel G)^[l] (R.pairCharge q)) ≤
        (1+A*‖q‖)*s / (1+min 1 c/(s+M)^2)^l := by
    intro G
    have he := hg _ _ _ R (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht q htq l
    rw [Nat.cast_succ] at he
    refine he.trans ?_
    calc
      _ ≤ (1+A*‖q‖)*s * (1/(1+c/(s+M)^2)^l) := by
        refine mul_le_mul ?_ (exp_geometric hc hs hu l) (exp_pos _).le (by positivity)
        change A*s*‖q‖ ≤ _
        nlinarith
      _ ≤ _ := by
        rw [mul_one_div]
        have hm : 0 < M := by linarith
        gcongr
        exact min_le_right _ _
  constructor
  · intro u t hu ht
    have he := h u t hu ht 0
    dsimp only at he
    rw [Function.iterate_zero_apply,pow_zero,div_one] at he
    exact (Gate.norm_bn_le _ 0).trans he
  · intro u t hu ht x hx l
    unfold pairedCut
    dsimp only
    rw [inner_averaged_bn _ _ hx]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Gate.norm_bn_le _ 0).trans (h u t hu ht l)) (norm_nonneg _))

end Kpz.Profile.Cut.Smear
