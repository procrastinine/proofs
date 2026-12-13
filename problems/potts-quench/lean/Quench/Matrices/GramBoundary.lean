module

public import Quench.Matrices.GramForms

/-!
# Costs of a finite exterior for two spin insertions

Replacing the outer propagation by the leading projection has an error
estimated by the normalized trace excess at the length of that exterior.
The bound is independent of the distance between the two spins.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}

def pair (A : Matrix X X ℝ) (f g : X → ℝ) (j l : ℕ) :=
  trace (diagonal f * A^j * diagonal g * A^l) / trace (A^(j+l))

namespace Peak

variable (P : Peak A) {F G : ℝ} {f g : X → ℝ}

def bulk (f g : X → ℝ) (j : ℕ) :=
  P.vector P.index ⬝ᵥ ((diagonal f * P.normalized^j * diagonal g) *ᵥ P.vector P.index)

include P in
theorem pair_eq (f g : X → ℝ) (j l : ℕ) : pair A f g j l = pair P.normalized f g j l := by
  unfold pair
  conv_rhs =>
    simp only [normalized, smul_pow, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_comm l j]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero P.high_pos.ne'))]

theorem exterior (M : Matrix X X ℝ) (l : ℕ)
    (h : ∀ i, |P.vector i ⬝ᵥ (M *ᵥ P.vector i)| ≤ F) :
    |trace (M * P.normalized^l) - P.vector P.index ⬝ᵥ (M *ᵥ P.vector P.index)| ≤
      P.excess l * F := by
  have he (i) : P.vector i ⬝ᵥ ((M * P.normalized^l) *ᵥ P.vector i) =
      P.ratio i^l * (P.vector i ⬝ᵥ (M *ᵥ P.vector i)) := by
    rw [← Matrix.mulVec_mulVec, eigen_power (P.eigen i), Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul]
  rw [P.gram.trace_eq, ← add_sum_erase _ _ (mem_univ P.index), he,
    P.ratio_high, one_pow, one_mul, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [excess, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [he, abs_mul, abs_of_nonneg (pow_nonneg (P.ratio_nonneg i) l)]
  exact mul_le_mul_of_nonneg_left (h i) (pow_nonneg (P.ratio_nonneg i) l)

theorem finite_error (j l : ℕ) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ i, |f i| ≤ F) (hg : ∀ i, |g i| ≤ G) :
    |pair A f g j l - P.bulk f g j| ≤ 2 * P.excess l * (F*G) := by
  let M := diagonal f * P.normalized^j * diagonal g
  let d := trace (P.normalized^(j+l))
  let r := P.bulk f g j
  let a := trace (M * P.normalized^l)
  have hd : 1 ≤ d := P.trace_lower _
  have he : |a-r| ≤ P.excess l * (F*G) :=
    P.exterior M l (fun i => P.sandwich_bound j i hF hG hf hg)
  have hr : |r| ≤ F*G := P.sandwich_bound j _ hF hG hf hg
  have hc : |r*(d-1)| ≤ P.excess l * (F*G) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hd), mul_comm, show d = _ from P.partition _,
      add_sub_cancel_left]
    exact mul_le_mul (P.excess_antitone (by omega)) hr (abs_nonneg _) (P.excess_nonneg _)
  rw [P.pair_eq]
  change |a/d-r| ≤ _
  have hd' := zero_lt_one.trans_le hd
  rw [div_sub' hd'.ne', abs_div, abs_of_pos hd', div_le_iff₀ hd']
  apply le_trans _ (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (by norm_num) (P.excess_nonneg _)) (mul_nonneg hF hG)) hd)
  rw [show a-d*r = a-r-r*(d-1) by ring]
  exact (abs_sub _ _).trans ((add_le_add he hc).trans_eq (by ring))

theorem centred {n : ℕ} (hr : P.excess n < 1) (hF : 0 ≤ F)
    (hf : ∀ i, |f i| ≤ F) (hz : ∀ k, trace (diagonal f * A^k) = 0) :
    (diagonal f *ᵥ P.vector P.index) ⬝ᵥ P.vector P.index = 0 := by
  have h (i) : |P.vector i ⬝ᵥ (diagonal f *ᵥ P.vector i)| ≤ F := by
    simpa using P.sandwich_bound 0 i hF zero_le_one hf
      (f := f) (g := fun _ => 1) (fun _ => by norm_num)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (P.excess_nonneg n) hr
  rw [dotProduct_comm, ← abs_eq_zero]
  refine le_antisymm ?_ (abs_nonneg _)
  have hl : Tendsto (fun k : ℕ => P.excess n^k * F) atTop (𝓝 0) := by
    simpa using ht.mul_const F
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have he := P.exterior _ (k*n) h
  have ht' : trace (diagonal f * P.normalized^(k*n)) = 0 := by
    rw [normalized, smul_pow, Matrix.mul_smul, trace_smul, hz, smul_zero]
  rw [ht',zero_sub,abs_neg] at he
  exact he.trans (mul_le_mul_of_nonneg_right (P.excess_mul n hk) hF)

theorem bulk_decay {j n : ℕ} (hn : 0 < n) {r : ℝ} (hr : P.excess n ≤ r) (hr' : r < 1)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : ∀ i, |f i| ≤ F) (hg : ∀ i, |g i| ≤ G)
    (hz : ∀ k, trace (diagonal f * A^k) = 0) :
    |P.bulk f g j| ≤ r^(j/n) * (F*G) := by
  rw [bulk, P.sandwich]
  exact P.centred_bound hn hr hF hG (diagonal_norm hf (P.gram.norm _))
    (diagonal_norm hg (P.gram.norm _)) (P.centred (hr.trans_lt hr') hF hf hz)

end Peak

end Quench.Heat
