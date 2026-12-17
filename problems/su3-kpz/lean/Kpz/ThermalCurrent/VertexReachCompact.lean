import Kpz.ThermalCurrent.VertexReachEnergy

/-!
# Uniform contraction after finitely many fresh sites

On the Hilbert--Schmidt unit sphere every matrix loses some mass in
finite time. The sets of matrices with strict loss are increasing
and open, so a single finite time and a single loss factor work
for the entire register.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

open Kpz.Profile.Scatter.Gap
variable [Nonempty α] [NeZero d]

omit [Nonempty α] [NeZero d] in
lemma cost_smul (R : Gate α d) (n : ℕ) (z : ℂ) (X : Mat α) :
    cost R n (z • X) = ‖z‖^2 * cost R n X := by
  induction n generalizing X with
  | zero =>
    rw [cost,cost,ntr_smul,mul_smul,← smul_sub,hn_smul,mul_pow]
  | succ n ih =>
    rw [cost_succ,cost_succ,mul_div_assoc']
    simp only [map_smul,ih,Finset.mul_sum]

omit [Nonempty α] [NeZero d] in
lemma continuous_cost (R : Gate α d) (n : ℕ) : Continuous (cost R n) := by
  induction n with
  | zero =>
    have h₁ : Continuous (fun X : Mat α => hn X) :=
      hsEquiv.toLinearMap.continuous_of_finiteDimensional.norm
    have h₂ : Continuous (fun X : Mat α => ntr X) :=
      continuous_const.mul continuous_id.matrix_trace
    exact (h₁.comp (continuous_id.sub (h₂.smul continuous_const))).pow 2
  | succ n ih =>
    simp_rw [show cost R (n+1) =
      (fun X => (∑ i, ∑ j, cost R n (step R i j X)) / (d:ℝ)) from funext (cost_succ _ _)]
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ih.comp (step R i j).continuous_of_finiteDimensional).div_const _

theorem finite_loss (hv : invisible R = ⊥) :
    ∃ k : ℕ, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ X : Mat α, cost R (k+1) X ≤ θ * hn X ^ 2 := by
  let S := {X : Mat α | hn X = 1}
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0:Mat α) 1).of_isClosed_subset
      (isClosed_eq hsEquiv.toLinearMap.continuous_of_finiteDimensional.norm continuous_const) ?_
    intro X hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Kpz.Profile.Scatter.operator_le_hn _).trans_eq hx
  let U := fun k => {X : Mat α | cost R (k+1) X < 1}
  obtain ⟨k,hk⟩ := hc.elim_directed_cover U
    (fun _ => isOpen_lt (continuous_cost _ _) continuous_const)
    (by
      intro X hx
      change hn X = 1 at hx
      rw [Set.mem_iUnion]
      by_contra! h
      have hh : ∀ n, cost R n X = hn X ^ 2 := by
        intro n
        refine (cost_le R n X).antisymm ?_
        rw [hx,one_pow]
        exact (not_lt.mp (h n)).trans (cost_decreasing _ _ _)
      have hz := cost_hidden hh
      rw [hv,Submodule.mem_bot] at hz
      simp [hz,hn] at hx)
    (fun i j => ⟨max i j,fun X hX => (cost_antitone R X (by omega :
      i+1 ≤ max i j+1)).trans_lt hX,fun X hX => (cost_antitone R X (by omega :
      j+1 ≤ max i j+1)).trans_lt hX⟩)
  have ht : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ X ∈ S, cost R (k+1) X ≤ θ := by
    by_cases hs : S.Nonempty
    · obtain ⟨B,hB,hb⟩ := hc.exists_isMaxOn hs (continuous_cost R (k+1)).continuousOn
      exact ⟨max (1/2) (cost R (k+1) B),lt_max_of_lt_left (by norm_num),
        max_lt (by norm_num) (hk hB),fun _ hx => (hb hx).trans (le_max_right _ _)⟩
    exact ⟨1/2,by norm_num,by norm_num,fun X hx => False.elim (hs ⟨X,hx⟩)⟩
  obtain ⟨θ,hp,hθ,hb⟩ := ht
  refine ⟨k,θ,hp,hθ,fun X => ?_⟩
  by_cases hx : X = 0
  · simpa [hx,hn] using cost_le R (k+1) X
  have ht : 0 < hn X := (hn_nonneg X).lt_of_ne (fun h => hx (hn_eq_zero h.symm))
  let z : ℂ := (hn X:ℂ)⁻¹
  have hz : ‖z‖ = (hn X)⁻¹ := by simp [z,abs_of_pos ht]
  have he : z • X ∈ S := show hn _ = 1 from by rw [hn_smul,hz,inv_mul_cancel₀ ht.ne']
  have hf := hb _ he
  rw [cost_smul,hz,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht),mul_comm] at hf
  exact hf

end Reach
end Kpz.ThermalCurrent
