module

public import Squeezing.WaveQuantumOccupation
public import Squeezing.WaveLocalizationInfluence
public import Squeezing.WaveLocalizationInterpolation

@[expose] public section

/-!
# Vacuum covariance from local excitation amplitudes
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

open scoped InnerProductSpace
variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open WaveLocalization DiffuseSpin
variable [Fintype ι] {u v : Config ι → H} {b c : ι → ℝ}

theorem vacuum_segment (hz : u 0 = 0) (hb : ∀ i, Excitation i u (b i))
    (hc : ∀ i, Excitation i v (c i)) (S : Finset (Config ι)) :
    ∑ x ∈ S, ‖⟪u x,v x⟫_ℂ‖ ≤ ∑ i, b i*c i := by
  calc
    _ ≤ ∑ x ∈ S, ∑ i, if 0 < x i then ‖u x‖*‖v x‖ else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x=0
      · subst x
        simp [hz]
      have hh : ∃ i, 0 < x i := by
        by_contra! he
        exact hx (funext fun i => Nat.eq_zero_of_le_zero (he i))
      obtain ⟨i,hi⟩ := hh
      apply (norm_inner_le_norm _ _).trans
      apply le_trans _ (single_le_sum (f:=fun j => if 0 < x j then ‖u x‖*‖v x‖ else 0)
        (fun _ _ => by split <;> positivity) (mem_univ i))
      rw [ite_eq_left hi]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [←sum_filter,←sq_le_sq₀ (by positivity) (mul_nonneg (hb i).positive (hc i).positive),
        mul_pow]
      exact (sum_mul_sq_le_sq_mul_sq _ (fun x => ‖u x‖) (fun x => ‖v x‖)).trans
        (mul_le_mul ((hb i).bound S) ((hc i).bound S) (by positivity) (sq_nonneg _))

/-- A nonvacuum configuration contributes to at least one occupied
site. Counting it at every such site only enlarges the bound. -/
theorem vacuum_covariance (hz : u 0 = 0) (hb : ∀ i, Excitation i u (b i))
    (hc : ∀ i, Excitation i v (c i)) :
    ‖∑' x, ⟪u x,v x⟫_ℂ‖ ≤ ∑ i, b i*c i := by
  have hn : 0 ≤ (fun x => ‖⟪u x,v x⟫_ℂ‖) := fun _ => norm_nonneg _
  have hs := vacuum_segment hz hb hc
  exact (norm_tsum_le_tsum_norm (summable_of_sum_le hn hs)).trans
    (Real.tsum_le_of_sum_le hn hs)

def covariance (u v : Config ι → H) := (∑' x, ⟪u x,v x⟫_ℂ).re

variable {κ α : Type*} [Fintype κ] [Fintype α] {B C : ℝ}
    {b' : κ → ι → ℝ} {c' : α → ι → ℝ}
    {U : κ → Config ι → H} {V : α → Config ι → H}

theorem covariance_schur (hz : ∀ i, U i 0 = 0) (hb : Schur b' B) (hc : Schur c' C)
    (hu : ∀ i j, Excitation j (U i) (b' i j)) (hv : ∀ i j, Excitation j (V i) (c' i j)) :
    Schur (fun i j => |covariance (U i) (V j)|) (B*C) := by
  have he (i j) : |covariance (U i) (V j)| ≤ 1*conv b' (fun k j => c' j k) i j := by
    rw [one_mul]
    exact (Complex.abs_re_le_norm _).trans (vacuum_covariance (hz i) (hu i) (hv j))
  simpa only [one_mul] using schur_bound (schur_conv hb hc.flip) zero_le_one
    (fun _ _ => abs_nonneg _) he

theorem vacuum_collective (hz : ∀ i, U i 0 = 0) (hb : Schur b' B)
    (hu : ∀ i j, Excitation j (U i) (b' i j)) (w : κ → ℝ) :
    |∑ i, ∑ j, w i*covariance (U i) (U j)*w j| ≤ (B*len w)^2 := by
  exact (collective (covariance_schur hz hb hb hu hu) w w).trans (le_of_eq (by ring))

theorem fluctuation_error (w : H) (X : κ → Observable ι H)
    (hz : ∀ i, X i (initial w) 0 = 0) (hb : Schur b' B)
    (hx : ∀ i j, Limited (bracket (annihilate j) (X i) (initial w)) (b' i j))
    (a : κ → ℝ) :
    |∑ i, ∑ j, a i*covariance (X i (initial w)) (X j (initial w))*a j| ≤ (B*len a)^2 :=
  vacuum_collective hz hb (fun i j => excitation_ladder (hb.nonneg i j) (hx i j)) a

theorem spin_error (w : H) (X : κ → Observable ι H)
    (hz : ∀ i, X i (initial w) 0 = 0) (hb : Schur b' B)
    (hx : ∀ i j, Limited (bracket (active j) (X i) (initial w)) (b' i j))
    (a : κ → ℝ) :
    |∑ i, ∑ j, a i*covariance (X i (initial w)) (X j (initial w))*a j| ≤ (B*len a)^2 :=
  vacuum_collective hz hb (fun i j => excitation_project (hb.nonneg i j) (hx i j)) a

end Squeezing.WaveQuantum
