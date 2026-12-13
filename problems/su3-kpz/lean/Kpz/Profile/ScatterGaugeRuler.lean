import Kpz.Profile.ScatterGaugeFundamental

/-!
# Dividing a displacement among separated scales

The number of labels at a scale can be chosen before fixing any
rapidities. Choosing the corresponding radius by the exact variance
then avoids any discretization of the desired macroscopic length.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

structure Ruler (d m : ℕ) (Z δ : ℝ) where
  width : Fin m → ℝ
  count : Fin m → ℕ
  levels : 1 ≤ m
  length : 0 < Z
  positive : 0 < δ
  small : δ ≤ 1/8
  pos : ∀ i, 0 < width i
  upper : ∀ i, width i ≤ δ
  spacing : ∀ i k, i < k → 48*m*width i ≤ width k
  allocation : ∀ i, count i * width i ^ 2 = (d+1:ℝ)*Z/m

namespace Ruler

theorem exists_ruler (d : ℕ) (hm : 1 ≤ m) (hz : 0 < Z)
    (hδ : 0 < δ) (hs : δ ≤ 1/8) : Nonempty (Ruler d m Z δ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  let A := (d+1:ℝ)*Z/m
  have ha : 0 < A := by unfold A;positivity
  obtain ⟨C,hC⟩ := exists_nat_gt (A/δ^2)
  have hc : 0 < (C:ℝ) := lt_trans (by positivity) hC
  let K := 48*m
  have hk : (1:ℝ) ≤ K := by unfold K;push_cast;linarith
  have hkp := zero_lt_one.trans_le hk
  let V := Real.sqrt (A/C)
  have hv : 0 < V := Real.sqrt_pos.2 (by positivity)
  have hv' : V^2 = A/C := Real.sq_sqrt (by positivity)
  have hl : V ≤ δ := by
    have he : A/C < δ^2 := (div_lt_iff₀ hc).mpr (by
      rw [mul_comm];exact (div_lt_iff₀ (by positivity)).mp hC)
    nlinarith
  let p := fun i : Fin m => K^(m-i.val)
  have hp (i : Fin m) : (p i:ℝ) = (K:ℝ)^(m-i.val) := Nat.cast_pow _ _
  have h₁ (i : Fin m) : (1:ℝ) ≤ p i := by rw [hp];exact one_le_pow₀ hk
  have h₂ (i : Fin m) := zero_lt_one.trans_le (h₁ i)
  refine ⟨⟨fun i => V/p i,fun i => C*(p i)^2,hm,hz,hδ,hs,
    fun i => div_pos hv (h₂ i),fun i => (div_le_self hv.le (h₁ i)).trans hl,?_,?_⟩⟩
  · intro i k hik
    have he : (K:ℝ)*p k ≤ p i := by
      rw [hp,hp,mul_comm,←pow_succ]
      exact pow_le_pow_right₀ hk (by omega)
    change 48*(m:ℝ)*(V/p i) ≤ V/p k
    rw [show 48*(m:ℝ) = K by unfold K;push_cast;rfl,←mul_div_assoc,
      div_le_div_iff₀ (h₂ i) (h₂ k)]
    linarith only [mul_le_mul_of_nonneg_left he hv.le]
  intro i
  push_cast
  change (C:ℝ)*(p i:ℝ)^2*(V/(p i:ℝ))^2 = A
  rw [div_pow,hv']
  field_simp [(h₂ i).ne']

variable (P : Ruler d m Z δ)

lemma total : (∑ i, P.count i * P.width i ^ 2) = (d+1:ℝ)*Z := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.levels; omega)
  simp only [P.allocation,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hm]

lemma eventually (P : Ruler d m Z δ) :
    ∀ᶠ N : ℝ in atTop, ∀ i, 1 ≤ δ*(N*P.width i) := by
  rw [eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop (1/(δ*P.width i))] with N hN
  linarith only [(div_le_iff₀ (mul_pos P.positive (P.pos i))).mp hN]

end Ruler
end Kpz.Profile.Gauge
