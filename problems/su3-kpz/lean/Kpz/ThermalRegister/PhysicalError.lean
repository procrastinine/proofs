import Kpz.ThermalRegister.PhysicalScalar

/-!
# Averaging the finite sweep

The contribution from three or more differences is estimated in
joint operator norm. At second order the pairwise approximation
is still made before averaging, while the first difference uses
only the tracial marginal of the marked site.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}

namespace ResponsePair
variable {U D : PairM α (Fin d)}


variable [NeZero d] [Nonempty α] {B : ℝ}

omit [NeZero d] [Nonempty α] in
lemma error_split (hn : ntr W = 1) (R : Gate α d) (X : Mat α) (U : PairM α (Fin d)) (q : One d) :
    contract W (registerSweep R X n) - X - coefficientSum W q U =
    contract W (residualSweep R (auxHom α _ X) univ) +
      (∑ i : Fin n, (contract W (vertexDelta R i (auxHom α _ X)) -
        diagonal W q i (entryBracket U U))) +
      ∑ i : Fin n, ∑ j ∈ Iio i, (contract W (vertexDelta R j (vertexDelta R i (auxHom α _ X))) -
        mixed W q i j (entryBracket U U)) := by
  rw [residualSweep,OrderedSweep.full,OrderedSweep.pairs_full,coefficientSum]
  simp only [map_sub,map_sum,contract_aux,hn,one_smul,Finset.sum_sub_distrib,singles]
  abel

lemma average_bound (hp : 0 ≤ W) (hn : ntr W = 1) (q : One d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c)
    (hδ : ∀ (i : Fin n) (Y : Joint α d n), ‖vertexDelta R i Y‖ ≤ a * ‖Y‖)
    (h₁ : ∀ i : Fin n, ‖contract W (vertexDelta R i (auxHom α _ X)) -
      diagonal W q i (entryBracket U U)‖ ≤ B)
    (h₂ : ∀ i j : Fin n, i ≠ j → ‖vertexDelta R j (vertexDelta R i (auxHom α _ X)) -
      commutatorTerm U q i j‖ ≤ b)
    (h₃ : ∀ i j : Fin n, i ≠ j → ‖commutatorTerm U q i j‖ ≤ c) :
    ‖contract W (registerSweep R X n) - X - coefficientSum W q U‖ ≤
      (n:ℝ)^3 * a * (b + c) + n * B + (n:ℝ)^2 * b := by
  have h₂' (i j : Fin n) (hij : i ≠ j) :
      ‖vertexDelta R j (vertexDelta R i (auxHom α _ X))‖ ≤ b+c :=
    by
      have hh := (norm_add_le ..).trans (add_le_add (h₂ i j hij) (h₃ i j hij))
      rwa [sub_add_cancel] at hh
  have hr := residual_bound R (auxHom α _ X) ha (add_nonneg hb hc) hδ h₂' univ
  rw [card_univ,Fintype.card_fin] at hr
  have hs := norm_sum_le_of_le univ (fun i _ => h₁ i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hs
  let F (j i : Fin n) := contract W (vertexDelta R j (vertexDelta R i (auxHom α _ X))) -
    mixed W q i j (entryBracket U U)
  have hF (i j : Fin n) (hij : i ≠ j) : ‖F j i‖ ≤ b := by
    dsimp only [F]
    rw [← hit_mixed W q hij U,← map_sub]
    exact (contract_norm hp hn _).trans (h₂ i j hij)
  have hm := sum_triangle hb hF univ
  simp only [univ_inter,card_univ,Fintype.card_fin] at hm
  rw [error_split hn]
  refine (norm_add_le ..).trans (add_le_add ?_ hm)
  exact (norm_add_le ..).trans (add_le_add ((contract_norm hp hn _).trans hr) hs)

def cost (d : ℕ) (C : ℝ) (q : One d) :=
  (2 * speed d C * (8 + 12 * speed d C) + 9 + 12 * speed d C) * interaction d C * ‖q‖

lemma cost_nonneg (d : ℕ) (hc : 0 ≤ C) (q : One d) : 0 ≤ cost d C q := by
  have := interaction_nonneg d C
  have := speed_nonneg d hc
  unfold cost
  positivity

private lemma scalar (m : ℕ) (he : 0 ≤ ε) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (m:ℝ)^3 * (2 * (l*t)) * ((6+12*l) * r * ε * t^3 + 2 * (r * ε * t^2)) +
      m * (3 * r * ε * t^3) + (m:ℝ)^2 * ((6+12*l) * r * ε * t^3) ≤
    (m:ℝ)^3 * (2*l*(8+12*l) + 9 + 12*l) * r * ε * t^3 := by
  have ht₂ : t^3 ≤ t^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) ht'
  have h₁ : (m:ℝ) ≤ m^3 := by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) m
  have h₂ : (m:ℝ)^2 ≤ m^3 := by
    by_cases h : m = 0
    · simp [h]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by decide)
  refine le_trans (b := (m:ℝ)^3 * (2 * (l*t)) * ((6+12*l) * r * ε * t^2 + 2 * (r * ε * t^2)) +
      (m:ℝ)^3 * (3 * r * ε * t^3) + (m:ℝ)^3 * ((6+12*l) * r * ε * t^3)) ?_ ?_
  · gcongr
  · exact le_of_eq (by ring)

theorem estimate (hex : Expansion L ε t C R A)
    (hp : 0 ≤ W) (hn : ntr W = 1) (hw : SpinInvariant V W)
    (hr : Commute R.R (auxHom α (Fin d) X + siteHom α (Fin d) q)) :
    ‖contract W (registerSweep R X n) - X - coefficientSum W q ((t:ℂ) • A)‖ ≤
      cost d C q * ε * t^3 * (n:ℝ)^3 := by
  have hl := speed_nonneg d hex.nonneg
  have hr' := interaction_nonneg d C
  have he := hex.width
  have ht := hex.small
  have ha : 0 ≤ 2 * (speed d C * t) := by positivity
  have hb : 0 ≤ (6+12*speed d C) * interaction d C * ε * t^3 * ‖q‖ := by positivity
  have hc : 0 ≤ 2 * (interaction d C * ε * t^2) * ‖q‖ := by positivity
  refine (average_bound hp hn q ha hb hc hex.delta_norm
    (hex.diagonal_error hp hn hw hr) (fun _ _ h => hex.mixed_error hr h)
    (fun _ _ h => hex.hit_norm h q)).trans ?_
  have hs := scalar n he ht hex.size hl (mul_nonneg hr' (norm_nonneg q))
  refine le_trans (le_of_eq ?_) (hs.trans_eq ?_)
  · ring
  · unfold cost
    ring

end ResponsePair
end Kpz.ThermalRegister.Response

