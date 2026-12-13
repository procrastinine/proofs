module

public import Squeezing.GraphEnergyMeanCuts

@[expose] public section

/-!
# Energy lost by averaging over spin measurements

Each pair of sectors coupled by a two-body operator is separated by
at most two spectral cuts. The sum of the absolute contributions of
all these pairs is bounded by five times the operator norm.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics GraphSpin
variable {N l k : ℕ} {G ρ : Op N}

theorem band_form (hb : Band 2 G) (v : Space N) :
    expval G v = ∑ p ∈ pairs N, entry G v v p.1 p.2 := by
  rw [sum_pairs,sum_entry]
  · rfl
  intro l k hl
  have he : P N l (G (P N k v)) = 0 := DFunLike.congr_fun (hb hl) v
  simp only [GraphDynamics.entry,P_hermitian,he,inner_zero_right,Complex.zero_re]

theorem entry_abs (G : Op N) (v : Space N) (l k : ℕ) :
    |entry G v v l k| ≤ ‖G‖ / 2 * (‖P N l v‖^2 + ‖P N k v‖^2) := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg _)).trans
  linarith only [mul_nonneg (norm_nonneg G) (sq_nonneg (‖P N l v‖-‖P N k v‖))]

theorem band_abs (G : Op N) (v : Space N) :
    ∑ p ∈ pairs N, |entry G v v p.1 p.2| ≤ 5*‖G‖*‖v‖^2 := by
  have hl := pair_left (N:=N) fun i => ‖P N i v‖
  have hr := pair_right (N:=N) fun i => ‖P N i v‖
  rw [resolution] at hl hr
  apply (Finset.sum_le_sum fun p _ => entry_abs G v p.1 p.2).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hl hr) (norm_nonneg G)]

theorem crossed_entry (G : Op N) (v : Space N) (i l k : ℕ) :
    entry G v v l k - (entry G (cut N i v) (cut N i v) l k +
      entry G (v-cut N i v) (v-cut N i v) l k) =
      if min l k ≤ i ∧ i < max l k then entry G v v l k else 0 := by
  simp only [GraphDynamics.entry,cut_P,map_sub]
  split_ifs <;> first | omega | simp

theorem crossed_count (N : ℕ) (hl : l ≤ k+2) (hk : k ≤ l+2) (x : ℝ) :
    ∑ i ∈ Finset.range (N/2), jump N i * (if min l k ≤ i ∧ i < max l k then x else 0)
      ≤ 2*N*|x| := by
  let s := (Finset.range (N/2)).filter fun i => min l k ≤ i ∧ i < max l k
  have hs : s ⊆ Finset.Ico (min l k) (max l k) :=
    fun _ hi => Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
  have hh := Finset.card_le_card hs
  rw [Nat.card_Ico] at hh
  have hx : (s.card:ℝ) ≤ 2 := by exact_mod_cast (show s.card ≤ 2 by omega)
  simp only [mul_ite,mul_zero,←Finset.sum_filter]
  calc
    _ ≤ ∑ _i ∈ s, (N:ℝ)*|x| := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨h₁,h₂⟩ := jump_bounds (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      exact (mul_le_mul_of_nonneg_left (le_abs_self x) h₁).trans
        (mul_le_mul_of_nonneg_right h₂ (abs_nonneg x))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_right hx (by positivity)

theorem cut_loss_form (hb : Band 2 G) (v : Space N) :
    ∑ i ∈ Finset.range (N/2), jump N i *
      (expval G v-expval (pinch (cut N i) G G) v) ≤ 10*N*‖G‖*‖v‖^2 := by
  have hs (i) : expval (pinch (cut N i) G G) v =
      expval G (cut N i v) + expval G (v-cut N i v) := by
    rw [pinch,QuarticThermal.form_add,sandwich_form (cut_symm _ _),
      sandwich_form (complement (cut_symm _ _)),sub_apply,one_apply_eq_self]
  simp only [hs,band_form hb,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    crossed_entry,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ p ∈ pairs N, 2*N*|entry G v v p.1 p.2| := by
      apply Finset.sum_le_sum
      intro p hp
      exact crossed_count N (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 _
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (band_abs G v) (Nat.cast_nonneg (α:=ℝ) N)]

theorem cut_loss (hb : Band 2 G) (d : Density ρ) :
    ∑ i ∈ Finset.range (N/2), jump N i *
      (mean ρ G-mean ρ (pinch (cut N i) G G)) ≤ 10*N*‖G‖ := by
  simp only [d.diagonal,←Finset.sum_sub_distrib,←mul_sub,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, d.p j * (10*N*‖G‖) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp_rw [mul_left_comm (jump N _) (d.p j),←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (d.p_nonneg _)
      simpa only [d.basis.norm_eq_one,one_pow,mul_one] using cut_loss_form hb (d.basis j)
    _ = _ := by rw [←Finset.sum_mul,d.sum_p,one_mul]

end Squeezing.GraphEnergy.MeanField
