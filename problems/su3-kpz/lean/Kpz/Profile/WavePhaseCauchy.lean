module

public import Kpz.Profile.WavePhaseResidues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elimination of a point from a Cauchy kernel

The Schur complement at `w` multiplies the remaining columns by
the scalar factor `(v-w)/(v-conj w)` and the rows by its conjugate.
The squared modulus of this factor is the relative squared distance
that appears in the density of two lines.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

def cauchy (u v : ℂ) := Complex.I / (v - conj u)
def factor (w v : ℂ) := (v-w)/(v-conj w)
def relative (w v : ℂ) : ℝ := ‖factor w v‖^2

variable {u v w : ℂ}

lemma upper_ne_conj (hu : 0 < u.im) (hv : 0 < v.im) : u ≠ conj v := by
  intro he
  rw [he,Complex.conj_im] at hu
  linarith

lemma cauchy_star (u v : ℂ) : conj (cauchy u v) = cauchy v u := by
  rw [cauchy,cauchy,map_div₀,Complex.conj_I,map_sub,starRingEnd_self_apply,
    ← neg_sub u (conj v),neg_div_neg_eq]

lemma cauchy_self (w : ℂ) : cauchy w w = (((2*w.im : ℝ)⁻¹ : ℝ):ℂ) := by
  rw [cauchy,← height, height_eq,Complex.ofReal_inv,div_mul_eq_div_div,
    div_self Complex.I_ne_zero,one_div]

lemma cauchy_nonzero (hu : 0 < u.im) (hv : 0 < v.im) : cauchy u v ≠ 0 :=
  div_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (upper_ne_conj hv hu))

lemma factor_nonzero (hw : 0 < w.im) (hv : 0 < v.im) (hne : w ≠ v) : factor w v ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr (upper_ne_conj hv hw))

lemma relative_comm (w v : ℂ) : relative w v = relative v w := by
  rw [relative,relative,factor,factor,norm_div,norm_div,norm_sub_rev w v,
    ← Complex.norm_conj (w-conj v), map_sub,starRingEnd_self_apply,norm_sub_rev (conj w) v]

lemma reflected_square (u v : ℂ) : ‖v-conj u‖^2 = ‖v-u‖^2 + 4*u.im*v.im := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

theorem relative_mem (hw : 0 < w.im) (hv : 0 < v.im) (hne : w ≠ v) :
    relative w v ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨pow_pos (norm_pos_iff.mpr (factor_nonzero hw hv hne)) 2, ?_⟩
  rw [relative,factor,norm_div,div_pow,div_le_iff₀
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (upper_ne_conj hv hw))) _),
    one_mul,reflected_square]
  exact le_add_of_nonneg_right (by positivity)

theorem relative_tendsto {α : Type*} {l : Filter α} {z : α → ℂ}
    (hw : 0 < w.im) (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => relative w (z i)) l (𝓝 0) := by
  simpa only [relative,factor,Pi.div_apply,sub_self,zero_div,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow] using
    (((hz.sub_const w).div (hz.sub_const (conj w))
      (sub_ne_zero.mpr (upper_ne_conj hw hw))).norm.pow 2)

lemma relative_log (hw : 0 < w.im) (hv : 0 < v.im) (hne : w ≠ v)
    {B : ℝ} (hb : ‖v-conj w‖ ≤ B) :
    |Real.log (relative w v)| ≤ 2 * (Real.log B + |Real.log ‖v-w‖|) := by
  obtain ⟨hp,h1⟩ := relative_mem hw hv hne
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (upper_ne_conj hv hw))
  rw [abs_of_nonpos (Real.log_nonpos hp.le h1),relative,factor,norm_div,Real.log_pow,
    Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)) hn.ne']
  push_cast
  linarith only [Real.log_le_log hn hb,neg_le_abs (Real.log ‖v-w‖)]

lemma cauchy_step (hu : 0 < u.im) (hv : 0 < v.im) (hw : 0 < w.im) :
    cauchy u v - cauchy u w * (cauchy w w)⁻¹ * cauchy w v =
      conj (factor w u) * cauchy u v * factor w v := by
  have huv := sub_ne_zero.mpr (upper_ne_conj hv hu)
  have huw := sub_ne_zero.mpr (upper_ne_conj hw hu)
  have hwv := sub_ne_zero.mpr (upper_ne_conj hv hw)
  have hww := sub_ne_zero.mpr (upper_ne_conj hw hw)
  simp only [cauchy,factor,map_div₀,map_sub,starRingEnd_self_apply,inv_div]
  rw [← neg_sub w (conj u)]
  field_simp
  ring

end Kpz.Profile.PhaseWord
