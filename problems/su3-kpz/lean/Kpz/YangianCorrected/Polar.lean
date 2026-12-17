import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module

/-!
# Analytic correction of nearly inverse pairs

Write a trial matrix and its continued adjoint as a pair. A polynomial
iteration produces exact inverses in finite dimensions while preserving
analytic dependence, linear symmetries and the adjoint relation on the
real parameters. The size of the correction is linear in the initial
defect, uniformly in the matrix dimensions.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Polar

open Filter Topology
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

def delta (X : A × A) := X.1 * X.2 - 1

def update (X : A × A) : A × A :=
  (X.1 - (2:ℂ)⁻¹ • (delta X * X.1), X.2 - (2:ℂ)⁻¹ • (X.2 * delta X))

def iterates (X : A × A) : ℕ → A × A
  | 0 => X
  | n+1 => update (iterates X n)

theorem delta_update (X : A × A) :
    delta (update X) =
      (4:ℂ)⁻¹ • (delta X * delta X * delta X) - ((3:ℂ)/4) • (delta X * delta X) := by
  simp only [delta,update,sub_mul,mul_sub,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
    mul_assoc]
  module

theorem delta_contract {X : A × A} (hx : ‖delta X‖ ≤ 1/2) :
    ‖delta (update X)‖ ≤ ‖delta X‖ / 2 := by
  rw [delta_update]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,norm_inv,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  have h₂ := norm_mul_le (delta X) (delta X)
  have h₃ := (norm_mul_le (delta X * delta X) (delta X)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by linarith))
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hx (norm_nonneg (delta X))]

theorem delta_geometric {X : A × A} (hx : ‖delta X‖ ≤ 1/2) (n : ℕ) :
    ‖delta (iterates X n)‖ ≤ ‖delta X‖ * (1/2:ℝ)^n := by
  induction n with
  | zero => simp [iterates]
  | succ n ih =>
    have ht := ih.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans hx)
    rw [iterates,pow_succ,← mul_assoc]
    exact (delta_contract ht).trans (by linarith only [ih])

theorem update_dist (X : A × A) : dist X (update X) ≤ ‖X‖ * ‖delta X‖ / 2 := by
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,update]
  simp only [sub_sub_cancel,norm_smul,norm_inv,Complex.norm_ofNat]
  apply max_le
  · apply le_trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_fst_le X) (norm_nonneg _)))
      (by norm_num))
    exact le_of_eq (by ring)
  · apply le_trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_snd_le X) (norm_nonneg _)))
      (by norm_num))
    exact le_of_eq (by ring)

variable {X : A × A}

theorem iterates_bounded (hx : ‖delta X‖ ≤ 1/2) (n : ℕ) :
    ‖iterates X n‖ ≤ 2 * ‖X‖ - ‖X‖ * (1/2:ℝ)^n := by
  induction n with
  | zero => simp [iterates]; linarith
  | succ n ih =>
    have hu : ‖iterates X n‖ ≤ 2 * ‖X‖ := ih.trans (sub_le_self _ (by positivity))
    have hv := (delta_geometric hx n).trans (mul_le_mul_of_nonneg_right hx (by positivity))
    have hw := (update_dist (iterates X n)).trans
      (div_le_div_of_nonneg_right (mul_le_mul hu hv (norm_nonneg _) (by positivity))
        (by norm_num))
    rw [iterates,pow_succ]
    have he := norm_le_norm_sub_add (update (iterates X n)) (iterates X n)
    rw [← dist_eq_norm,dist_comm] at he
    linarith only [hw,he,ih]

theorem iterates_difference (hx : ‖delta X‖ ≤ 1/2) (n : ℕ) :
    dist (iterates X n) (iterates X (n+1)) ≤ (‖X‖ * ‖delta X‖) * (1/2:ℝ)^n := by
  rw [iterates]
  have hu := (iterates_bounded hx n).trans (sub_le_self _ (by positivity))
  exact (update_dist _).trans ((div_le_div_of_nonneg_right (mul_le_mul hu
    (delta_geometric hx n) (norm_nonneg _) (by positivity))
    (by norm_num)).trans_eq (by ring))

def normalize (X : A × A) := limUnder atTop (iterates X)

variable [CompleteSpace A]

theorem converge (hx : ‖delta X‖ ≤ 1/2) :
    Tendsto (iterates X) atTop (𝓝 (normalize X)) :=
  (cauchySeq_of_le_geometric (1/2) _ (by norm_num) (iterates_difference hx)).tendsto_limUnder

theorem inverse (hx : ‖delta X‖ ≤ 1/2) :
    (normalize X).1 * (normalize X).2 = 1 := by
  have hv := converge hx
  have hz : Tendsto (fun n => delta (iterates X n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (delta_geometric hx)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ‖delta X‖)
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((hv.fst_nhds.mul hv.snd_nhds).sub (tendsto_const_nhds (x := (1:A)))) hz)

theorem correction (hx : ‖delta X‖ ≤ 1/2) :
    ‖normalize X - X‖ ≤ 2 * ‖X‖ * ‖delta X‖ := by
  have hd := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num)
    (iterates_difference hx) (converge hx)
  rw [iterates,dist_comm,dist_eq_norm] at hd
  exact hd.trans_eq (by ring)

omit [CompleteSpace A] in
theorem differentiable_iterates {D : Set ℂ} {F : ℂ → A × A}
    (h : DifferentiableOn ℂ F D) (n : ℕ) :
    DifferentiableOn ℂ (fun z => iterates (F z) n) D := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hd : DifferentiableOn ℂ (fun z => delta (iterates (F z) n)) D :=
      (ih.fst.mul ih.snd).sub_const 1
    exact (ih.fst.sub ((hd.mul ih.fst).const_smul (2:ℂ)⁻¹)).prodMk
      (ih.snd.sub ((ih.snd.mul hd).const_smul (2:ℂ)⁻¹))

theorem differentiable {D : Set ℂ} (hd : IsOpen D) {F : ℂ → A × A}
    (h : DifferentiableOn ℂ F D) (hx : ∀ z ∈ D, ‖delta (F z)‖ ≤ 1/2)
    {B : ℝ} (hb : ∀ z ∈ D, ‖F z‖ ≤ B) : DifferentiableOn ℂ (fun z => normalize (F z)) D := by
  have hv : TendstoUniformlyOn (fun n z => iterates (F z) n)
      (fun z => normalize (F z)) atTop D := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have ht : Tendsto (fun n : ℕ => B * (1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm]
    apply lt_of_le_of_lt _ hn
    have hw := dist_le_of_le_geometric_of_tendsto (1/2) _ (by norm_num)
      (iterates_difference (hx z hz)) (converge (hx z hz)) n
    refine hw.trans ?_
    have hq := mul_le_mul (hb z hz) (hx z hz) (norm_nonneg _) ((norm_nonneg _).trans (hb z hz))
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 - 1/2)]
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq (by ring)
  exact hv.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall
    (differentiable_iterates h)) hd

theorem commute (hx : ‖delta X‖ ≤ 1/2) (T : A) (hl : Commute T X.1) (hr : Commute T X.2) :
    Commute T (normalize X).1 ∧ Commute T (normalize X).2 := by
  have h (n : ℕ) : Commute T (iterates X n).1 ∧ Commute T (iterates X n).2 := by
    induction n with
    | zero => exact ⟨hl,hr⟩
    | succ n ih =>
      have hd : Commute T (delta (iterates X n)) :=
        (ih.1.mul_right ih.2).sub_right (Commute.one_right _)
      exact ⟨ih.1.sub_right ((hd.mul_right ih.1).smul_right _),
        ih.2.sub_right ((ih.2.mul_right hd).smul_right _)⟩
  have ht := converge hx
  have aux {f : ℕ → A} {Y : A} (hf : Tendsto f atTop (𝓝 Y))
      (hy : ∀ n, Commute T (f n)) : Commute T Y := by
    exact tendsto_nhds_unique (hf.const_mul T)
      ((hf.mul_const T).congr' (Eventually.of_forall fun n => (hy n).eq.symm))
  exact ⟨aux ht.fst_nhds (fun n => (h n).1),aux ht.snd_nhds (fun n => (h n).2)⟩

theorem adjoint [StarRing A] [StarModule ℂ A] [ContinuousStar A]
    (hx : ‖delta X‖ ≤ 1/2) (hs : star X.2 = X.1) :
    star (normalize X).2 = (normalize X).1 := by
  have h (n : ℕ) : star (iterates X n).2 = (iterates X n).1 := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      have hg := congrArg star ih
      rw [star_star] at hg
      simp only [iterates,update,delta,star_sub,star_smul,star_mul,star_one,
        star_inv₀,star_ofNat,ih,← hg]
  have ht := converge hx
  exact tendsto_nhds_unique (ht.snd_nhds.star)
    (ht.fst_nhds.congr' (Eventually.of_forall fun n => (h n).symm))

theorem unitary [StarRing A] [StarModule ℂ A] [ContinuousStar A] [IsDedekindFiniteMonoid A]
    (hx : ‖delta X‖ ≤ 1/2) (hs : star X.2 = X.1) :
    star (normalize X).2 * (normalize X).2 = 1 ∧
    (normalize X).2 * star (normalize X).2 = 1 := by
  rw [adjoint hx hs]
  exact ⟨inverse hx,mul_eq_one_comm.mp (inverse hx)⟩

end Polar
end Kpz.Yangian.Corrected
