import Kpz.Profile.WaveAbsorption

/-!
# Measurability of rows

Each matrix element between words is a finite product of transfer maps.
It varies continuously with a continuous one-site gate. Expanding in the
word basis twice then gives strong measurability for both orientations of
the row applied to an arbitrary tracial vector.
-/
noncomputable section
open Matrix MeasureTheory Filter
open scoped Topology Kronecker ComplexConjugate
namespace Kpz.Profile
open Kpz.Rows Kpz.Rows.Gate Kpz.CurrentBound Kpz.Setting Kpz.LaxFamily

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
variable {G : ℝ → Gate α d}

lemma continuous_transfer (h : Continuous (fun u => (G u).R))
    {M : ℝ → Matrix α α ℂ} (hm : Continuous M) (Y Z : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun u => (G u).Phi (M u) Y Z) := by
  have hM : Continuous (fun u => auxHom α (Fin d) (M u)) := by
    refine continuous_matrix fun i j => ?_
    simp only [auxHom_apply]
    exact (hm.matrix_elem _ _).mul continuous_const
  have hf : Continuous (fun u => siteHom α (Fin d) Z *
      ((G u).Rᴴ * (auxHom α (Fin d) (M u) * siteHom α (Fin d) Y) * (G u).R)) :=
    continuous_const.matrix_mul ((h.matrix_conjTranspose.matrix_mul
      (hM.matrix_mul continuous_const)).matrix_mul h)
  refine continuous_matrix fun i j => ?_
  unfold Gate.Phi ptrS
  exact continuous_const.mul (continuous_finsetSum _ fun x _ => hf.matrix_elem _ _)

lemma continuous_sector_chain (h : Continuous (fun u => (G u).R))
    (A B : ℤ → Matrix (Fin d) (Fin d) ℂ) (a : ℤ) (m : ℕ)
    {M : ℝ → Matrix α α ℂ} (hm : Continuous M) :
    Continuous (fun u => (G u).chn A B a m (M u)) := by
  induction m generalizing M with
  | zero => exact hm
  | succ m ih =>
    simp only [Gate.chn]
    exact ih (continuous_transfer h hm _ _)

variable [NeZero d]

lemma continuous_word_coefficient (h : Continuous (fun u => (G u).R))
    (w w' : Word d) : Continuous (fun u => (G u).coef w w') := by
  unfold Gate.coef Gate.cv tauA
  exact continuous_const.mul (continuous_sector_chain h _ _ _ _ continuous_const).matrix_trace

private lemma word_expansion (y : Hs d) : HasSum (fun w => (y w:ℂ) • ew w) y := by
  have h := lp.hasSum_single (by simp) y
  simp only [ew,← lp.single_smul,smul_eq_mul,mul_one]
  exact h

private lemma word_measurable {f : ℝ → Hs d}
    (h : ∀ w, Continuous (fun u => f u w)) : StronglyMeasurable f := by
  let g (s : Finset (Word d)) := ∑ w ∈ s, fun u => (f u w:ℂ) • ew w
  refine stronglyMeasurable_of_tendsto (f := g) atTop (fun s => ?_) (tendsto_pi_nhds.mpr ?_)
  · exact s.stronglyMeasurable_sum fun w _ => ((h w).smul continuous_const).stronglyMeasurable
  · intro u
    simp only [g,Finset.sum_apply]
    exact word_expansion (f u)

lemma stronglyMeasurable_of_word_coefficients {T : ℝ → Hs d →L[ℂ] Hs d}
    (h : ∀ w w', Continuous (fun u => T u (ew w) w')) (y : Hs d) :
    StronglyMeasurable (fun u => T u y) := by
  let g (s : Finset (Word d)) := ∑ w ∈ s, fun u => (y w:ℂ) • T u (ew w)
  refine stronglyMeasurable_of_tendsto (f := g) atTop (fun s => ?_) (tendsto_pi_nhds.mpr ?_)
  · refine s.stronglyMeasurable_sum ?_
    intro w _
    have hw : StronglyMeasurable (fun u => T u (ew w)) :=
      word_measurable (f := fun u => T u (ew w)) (h w)
    exact hw.const_smul (y w : ℂ)
  · intro u
    have hu := (word_expansion y).mapL (T u)
    simp only [map_smul] at hu
    simp only [g,Finset.sum_apply]
    exact hu

variable [Nonempty α]

theorem stronglyMeasurable_rows (h : Continuous (fun u => (G u).R)) (y : Hs d) :
    StronglyMeasurable (fun u => (G u).Trow y) ∧
      StronglyMeasurable (fun u => (G u).TrowA y) := by
  constructor
  · refine stronglyMeasurable_of_word_coefficients (T := fun u => (G u).Trow) ?_ y
    intro w w'
    simp only [Gate.Trow_ew]
    exact continuous_word_coefficient h _ _
  · refine stronglyMeasurable_of_word_coefficients (T := fun u => (G u).TrowA) ?_ y
    intro w w'
    simp only [Gate.TrowA_ew]
    exact (continuous_word_coefficient h _ _).star

variable {N : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
variable {F : LaxData S ι} {s : ℕ}

omit [NeZero d] in
lemma continuous_real_gate (hF : F.R1) (hs : 1 ≤ s) :
    Continuous (fun u => (laxGate F hF s hs u).R) := by
  simp only [laxGate_R,laxR_eq,Rof]
  have hm : Continuous (fun u : ℝ => (↑(Real.sqrt (u^2+F.W s)) : ℂ)⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    intro u
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (lax_W_pos F hF hs u)).ne'
  exact hm.smul ((Complex.continuous_ofReal.smul
    (continuous_const (y := (1 : Matrix (ι s × Fin d) (ι s × Fin d) ℂ)))).add
    (continuous_const (y := Complex.I • Zof (F.aux s) F.κX (F.c s))))

end Kpz.Profile
