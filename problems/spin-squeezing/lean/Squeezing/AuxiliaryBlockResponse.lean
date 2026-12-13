module

public import Squeezing.AuxiliaryBlockWard

@[expose] public section

/-!
# Static susceptibility of a tilted spin block

The limiting transverse variance equals the mean polarization divided
by the dimensionless field strength. This limit also gives the second
derivative of the log partition function for a perpendicular field.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open ChainOperators Conjecture Layer.Thermal Filter
open scoped Topology

variable {n : ℕ} {x y u w r ω β : ℝ} {U W V M : ℕ → ℝ}

theorem transverse_factor (hn : 0 < n) (J : ℝ) (hw : 0 < β*ω) (h : x^2+y^2=1) :
    gibbs (H n J ω x y) (jz (2*n)^2) β / volume n^2 =
      (offset (β*ω) (1/volume n) - 1/volume n/2) * polarization n (β*J) (β*ω) := by
  have ht := volume_pos hn
  have hh : 0 < Real.exp (β*ω/volume n)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hw ht))
  rw [←aligned n J ω β h,offset,mul_one_div]
  have he := transverse_identity n J ω β h
  dsimp only at he
  field_simp
  linear_combination he

theorem transverse_limit {J ω β x y : ℕ → ℝ} (h : ∀ n, x n^2+y n^2=1)
    (ho : Ordered u r) (hu : Tendsto (fun n => β n*J n) atTop (𝓝 u))
    (hw : 0 < w) (hf : Tendsto (fun n => β n*ω n) atTop (𝓝 w)) :
    Tendsto (fun n => gibbs (H n (J n) (ω n) (x n) (y n))
      (jz (2*n)^2) (β n) / volume n^2) atTop (𝓝 (response w r/w)) := by
  have ht := ((offset_limit hw hf).sub (inv_volume.div_const 2)).mul
    (polarization_limit ho hu hw hf)
  rw [zero_div,sub_zero,one_div,inv_mul_eq_div] at ht
  apply ht.congr'
  filter_upwards [volume_large,hf.eventually (eventually_gt_nhds hw)] with n hn hv
  exact (transverse_factor hn (J n) hv (h n)).symm

theorem orthogonal_limit {J ω β x y : ℕ → ℝ} (h : ∀ n, x n^2+y n^2=1)
    (ho : Ordered u r) (hu : Tendsto (fun n => β n*J n) atTop (𝓝 u))
    (hw : 0 < w) (hf : Tendsto (fun n => β n*ω n) atTop (𝓝 w)) :
    Tendsto (fun n => gibbs (H n (J n) (ω n) (x n) (y n))
      (planar (2*n) (-(y n)) (x n)^2) (β n) / volume n^2) atTop (𝓝 (response w r/w)) := by
  apply (transverse_limit h ho hu hw hf).congr'
  filter_upwards with n
  rw [(centered_plane n (J n) (ω n) (β n) (h n)).2.2]

def partition (n : ℕ) (u w : ℝ) := mass n u (selector n w)

theorem partition_pos (n : ℕ) (u w : ℝ) : 0 < partition n u w :=
  mass_pos _ _ (selector_pos _ _)

theorem partition_gibbs (n : ℕ) (J ω β : ℝ) (h : x^2+y^2=1) :
    basisTrace (NormedSpace.exp ((-β:ℂ) • H n J ω x y)) =
      (partition n (β*J) (β*ω):ℂ) := by
  have hv := inverse_turn (planar (2*n) (-y) x) (-quarter)
  rw [neg_neg] at hv
  rw [←trace_transfer (exp_intertwines (scalar (rotated n J ω h) (-(β:ℂ)))) (inverse_turn _ _) hv,
    HybridGibbs.trace_eq,LinearMap.trace_eq_sum_inner _ (levels n).B,partition,mass,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←boltzmann]
  let b := (levels n).B
  change inner ℂ (b i) (NormedSpace.exp ((-β:ℂ) • axialH n J ω) (b i)) = _
  have he : ((-β:ℂ) • axialH n J ω) (b i) = ((-β*level J ω i:ℝ):ℂ) • b i := by
    rw [smul_apply,axial_eigen,smul_smul,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [HybridGibbs.exp_eigen _ _ _ he,inner_smul_right,inner_self_eq_norm_sq_to_K,b.norm_eq_one]
  simp

theorem convex (n : ℕ) (u w v : ℝ) :
    (v-w)*polarization n u w ≤ Real.log (partition n u v) - Real.log (partition n u w) := by
  let p := polarization n u w
  have he : partition n u w ≤ Real.exp (-(v-w)*p)*partition n u v := by
    have hi (i : Index n) :
        exchangeWeight u i * selector n w (q i) * ((v-w)*(axial i/volume n-p)+1) ≤
          Real.exp (-(v-w)*p) * (exchangeWeight u i * selector n v (q i)) := by
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
        (mul_pos (exchange_pos _ _) (selector_pos _ _ _)).le).trans_eq
      rw [q,selector_eq,selector_eq,mul_assoc,mul_left_comm (Real.exp _),←Real.exp_add,
        ←Real.exp_add]
      congr 2
      ring
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
    rw [←Finset.mul_sum] at hs
    apply le_trans _ hs
    have hp : p * partition n u w =
        ∑ i : Index n, exchangeWeight u i * selector n w (q i) * (axial i/volume n) :=
      div_mul_cancel₀ _ (partition_pos _ _ _).ne'
    have hh (i : Index n) :
        exchangeWeight u i * selector n w (q i) * ((v-w)*(axial i/volume n-p)+1) =
        (v-w)*(exchangeWeight u i * selector n w (q i) * (axial i/volume n)) +
        (1-(v-w)*p)*(exchangeWeight u i * selector n w (q i)) := by ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←hp]
    change partition n u w ≤ _ + _*partition n u w
    exact le_of_eq (by ring)
  have ht := Real.log_le_log (partition_pos n u w) he
  rw [Real.log_mul (Real.exp_pos _).ne' (partition_pos _ _ _).ne',Real.log_exp] at ht
  change (v-w)*p ≤ _
  linarith only [ht]

end Squeezing.AuxiliaryBlock
