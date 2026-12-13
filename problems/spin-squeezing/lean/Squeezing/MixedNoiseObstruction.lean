module

public import Squeezing.MixedNoiseAverage

@[expose] public section

/-!
# A Gaussian obstruction for arbitrary spin states

Suppose the unrotated cross moment is at most $C+|A|$ in magnitude,
the axial second moment is $N/4$, and the mean spin points along the
first axis. A Gaussian variance at least $cA^2/N$ then forces cost
at least $1/(2+C^2+1/c)$ on every admissible readout. No lower bound
on the contrast and no explicit form of the input state are needed.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Conjecture Mixed
open scoped NNReal

variable {N : ℕ} {ρ : Op N} {A C c p V B u v q : ℝ} {d : ℝ≥0}

theorem attenuation_le_one {d : ℝ} (hd : 0 ≤ d) : attenuation d ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem bounded_contrast (hN : 0 < N) (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hy : mean ρ (jy N) = 0) (d : ℝ≥0) :
    magnetization (common d ρ)^2 ≤ 1 := by
  rw [average_magnetization hy,mul_pow,attenuation_sq]
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr d.2))).trans (density_bounds hN hρ ht).1

theorem general_det (hN : 0 < N) (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hy : mean ρ (jy N) = 0) (hq : mean ρ ((jz N)^2) = N/4) (d : ℝ≥0) :
    (1+N*(d:ℝ))*magnetization (common d ρ)^2 ≤
      secondY (common d ρ) - cross (common d ρ)^2 := by
  have hd : 0 ≤ (d:ℝ) := d.2
  obtain ⟨_,hX,_,hY,_⟩ := density_bounds hN hρ ht
  have hu := uncertainty hN hρ hq
  have hg := gaussian_loss hd
  have he : 0 ≤ 1 - Real.exp (-(2*(d:ℝ))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  rw [average_magnetization hy,average_secondY,average_cross,mul_pow,mul_pow,attenuation_sq]
  linear_combination Real.exp (-(d:ℝ))*hu +
    ((1-Real.exp (-(2*(d:ℝ))))/2)*hX + ((N:ℝ)*magnetization ρ^2/2)*hg +
    ((1-Real.exp (-(d:ℝ)))^2/2)*hY

theorem determinant_inequality (he : u^2+v^2=1) :
    V-B^2 ≤ (1+V)*(V*u^2+2*B*u*v+v^2) := by
  linear_combination sq_nonneg (V*u+B*v) + sq_nonneg (B*u+v) - (V-B^2)*he

theorem cross_inequality (hc : 0 < c) (hB : |B| ≤ C+|A|) :
    1+B^2 ≤ (1+C^2+1/c)*(1+c*A^2) := by
  have hb := pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [sq_abs] at hb
  have h : 0 ≤ (c*C*|A|-1)^2/c := by positivity
  rw [sub_sq,mul_pow _ |A|,sq_abs] at h
  rw [add_sq,sq_abs] at hb
  field_simp at h ⊢
  linear_combination c*hb + h + sq_nonneg (c*A)

theorem floor_arithmetic (hp : p ≠ 0) (hp' : p^2 ≤ 1) (hc : 0 < c)
    (hB : |B| ≤ C+|A|) (hd : (1+c*A^2)*p^2 ≤ V-B^2)
    (he : u^2+v^2 = 1) (hw : V*u^2+2*B*u*v+v^2 ≤ q*p^2) :
    1/(2+C^2+1/c) ≤ q := by
  have hD : 0 < V-B^2 := lt_of_lt_of_le (by positivity) hd
  have hV : 0 < 1+V := by linarith only [hD,sq_nonneg B]
  have hF : 0 < 2+C^2+1/c := by positivity
  have hq := (determinant_inequality (V:=V) (B:=B) he).trans
    (mul_le_mul_of_nonneg_left hw hV.le)
  have hQ : 0 ≤ q := by
    have hh : 0 < q * p^2 := pos_of_mul_pos_right (hD.trans_le hq) hV.le
    exact (pos_of_mul_pos_left hh (sq_nonneg _)).le
  have hh : (1+V)*p^2 ≤ (2+C^2+1/c)*(V-B^2) := by
    linear_combination (V-B^2)*hp' + p^2*cross_inequality hc hB + (1+C^2+1/c)*hd
  rw [div_le_iff₀ hF]
  apply le_of_mul_le_mul_right _ hD
  linear_combination hq + q*hh

theorem general_floor (hN : 0 < N) (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hy : mean ρ (jy N) = 0) (hz : mean ρ (jz N) = 0)
    (hq : mean ρ ((jz N)^2) = N/4) (hB : |cross ρ| ≤ C+|A|)
    (hc : 0 < c) (hd : c*A^2/N ≤ (d:ℝ)) (hw : Witness (common d ρ) q) :
    1/(2+C^2+1/c) ≤ q := by
  have hy' : mean (common d ρ) (jy N) = 0 := average_plane hy hz d 1 0
  have hz' : mean (common d ρ) (jz N) = 0 := by
    rw [←PathQuench.transverse_z,average_plane hy hz]
  have hq' : secondZ (common d ρ) = 1 := by rw [average_secondZ,secondZ_eq hN hq]
  obtain ⟨hp,u,v,he,hu⟩ := (witness_plane hN hy' hz' hq').mp hw
  have hb : |cross (common d ρ)| ≤ C+|A| := by
    rw [average_cross,abs_mul,abs_of_pos (show 0 < attenuation d from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (attenuation_le_one (show 0 ≤ (d:ℝ) from d.2))).trans hB
  apply floor_arithmetic hp (bounded_contrast hN hρ ht hy d) hc hb _ he hu
  apply le_trans _ (general_det hN hρ ht hy hq d)
  rw [div_le_iff₀ (by positivity),mul_comm (d:ℝ)] at hd
  exact mul_le_mul_of_nonneg_right (add_le_add_right hd _) (sq_nonneg _)

end Squeezing.MixedNoise
