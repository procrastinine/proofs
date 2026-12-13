module

public import Quench.Potts.Torus.SpinPowerSum
public import Quench.Matrices.GramWindow

/-!
# Averaging a one-dimensional power at the lattice contact

For any integrable power the bound is uniform in the block size and
includes the coincident sites. Telescoping the primitive avoids a
separate comparison between sums and integrals.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.SpinTorus

open Real Heat

variable {x u : ℝ} {j n : ℕ}

theorem contact_step (hx : 0 ≤ x) (hu : 0 ≤ u) (hu' : u < 1) :
    (1-u)*(x+1)^(-u) ≤ (x+1)^(1-u)-x^(1-u) := by
  have hp : 0 < x+1 := by positivity
  have ha := sub_pos.mpr hu'
  have he := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ -(x+1)⁻¹ from neg_le_neg (inv_le_one_of_one_le₀ (by linarith))) ha.le
    (show 1-u ≤ 1 by linarith)
  rw [show 1 + -(x+1)⁻¹ = x/(x+1) by field_simp;ring, Real.div_rpow hx hp.le,
    div_le_iff₀ (by positivity), add_mul, one_mul, mul_neg, neg_mul] at he
  have ht : (x+1)^(1-u) / (x+1) = (x+1)^(-u) := by
    rw [← Real.rpow_sub_one hp.ne',show 1-u-1 = -u by ring]
  rw [mul_assoc,← div_eq_inv_mul,ht] at he
  linarith

theorem contact_sum (hu : 0 ≤ u) (hu' : u < 1) (j : ℕ) :
    (∑ t ∈ range j, (↑(t+1:ℕ):ℝ)^(-u)) ≤ (j:ℝ)^(1-u)/(1-u) := by
  rw [le_div_iff₀ (sub_pos.mpr hu'),mul_comm,Finset.mul_sum]
  let F (k : ℕ) := (k:ℝ)^(1-u)
  have h (t : ℕ) : (1-u)*(↑(t+1:ℕ):ℝ)^(-u) ≤ F (t+1) - F t := by
    simpa only [F,Nat.cast_add,Nat.cast_one] using contact_step (Nat.cast_nonneg t) hu hu'
  refine (sum_le_sum fun t _ => h t).trans ?_
  rw [sum_range_sub]
  exact sub_le_self _ (show 0 ≤ F 0 by unfold F;positivity)

theorem distance_sum (g : ℕ → ℝ) (hg : ∀ t, 0 ≤ g t) (a : Fin j) :
    (∑ b : Fin j, g (distance a b)) ≤ 2 * ∑ t ∈ range j, g t := by
  rw [← sum_filter_add_sum_filter_not _ (fun b => b.val ≤ a.val),two_mul]
  refine add_le_add ?_ ?_
  all_goals
    refine sum_le_sum_of_injOn (distance a) ?_ ?_ (fun _ _ => le_rfl) (fun t _ _ => hg t)
    · intro b hb c hc he
      simp only [mem_coe,mem_filter] at hb hc
      unfold distance at he
      omega
    · intro t ht
      obtain ⟨b,_,rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (distance_lt a b)

/-- A block average of a time difference bounded by an integrable power. -/
theorem contact_average (hu : 0 ≤ u) (hu' : u < 1) (hj : 0 < j) (n : ℕ) :
    Heat.window j n (fun t _ => ((n:ℝ)/(t+1:ℕ))^u) ≤ 2/(1-u)*((n:ℝ)/j)^u := by
  let : NeZero j := ⟨hj.ne'⟩
  let g (t : ℕ) := (↑(t+1:ℕ):ℝ)^(-u)
  have h (a : Fin j) : (∑ b : Fin j, g (distance a b)) ≤ 2*((j:ℝ)^(1-u)/(1-u)) :=
    (distance_sum g (fun _ => by unfold g;positivity) a).trans
      (mul_le_mul_of_nonneg_left (contact_sum hu hu' _) (by norm_num))
  unfold Heat.window
  refine le_trans (b := intervalMean j (fun _ => 2/(1-u)*((n:ℝ)/j)^u)) ?_
    (intervalMean_const _).le
  refine intervalMean_mono fun a => ?_
  simp only [intervalMean,Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  simp only [div_eq_mul_inv,← Real.rpow_neg (Nat.cast_nonneg _),← Finset.mul_sum]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h a)
    (show 0 ≤ (n:ℝ)^u by positivity)) (show 0 ≤ (j:ℝ)⁻¹ by positivity)
  refine he.trans_eq ?_
  rw [Real.rpow_sub (by positivity : 0 < (j:ℝ)),Real.rpow_one,
    Real.rpow_neg (by positivity : 0 ≤ (j:ℝ))]
  field_simp

end Quench.Potts.SpinTorus
end
