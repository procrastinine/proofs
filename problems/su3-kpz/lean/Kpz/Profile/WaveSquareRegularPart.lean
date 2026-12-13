module

public import Kpz.Profile.WaveSquareMovingSlope
public import Kpz.Profile.WaveSquareMultiplication
public import Kpz.Profile.WaveSquareDisks

/-!
# The continuous part of the Cauchy kernel

A holomorphic function of the two spectral variables has a continuous
divided difference on the torus. When the diagonal is one it gives the
correction to the initial sign operator.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

lemma active (i : ℤ) (x : Point) : mode i x ≠ 0 := _root_.Circle.coe_ne_zero _

lemma active_norm (i : ℤ) (x : Point) : ‖mode i x‖ = 1 := _root_.Circle.norm_coe _

lemma inv_mode (i : ℤ) (x : Point) : conj (mode i x) = (mode i x)⁻¹ := by
  rw [mode,fourier_apply,← _root_.Circle.coe_inv_eq_conj,_root_.Circle.coe_inv]

lemma mode_injective : Function.Injective (mode 1) := by
  intro x y h
  rw [mode,mode,fourier_one,fourier_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

lemma punctured : IsOpen nonzero :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

variable {g : ℂ × ℂ → ℂ}

lemma quotient_continuous (h : DifferentiableOn ℂ g nonzero) :
    Continuous (fun p : Point × Point =>
      dslope (fun b => g (mode 1 p.1,b)) (mode 1 p.1) (mode 1 p.2)) := by
  have ha := (fourier (1:ℤ) (T := 1)).continuous.comp (continuous_fst (Y := Point))
  have hb := (fourier (1:ℤ) (T := 1)).continuous.comp (continuous_snd (X := Point))
  let F := fun (p : Point × Point) (z : ℂ) => g (mode 1 p.1,z)
  refine Disk.moving_slope (F := F) (s := {z : ℂ | z ≠ 0}) isOpen_ne ?_ ?_ ha hb
    (fun _ => active _ _) (fun _ => active _ _)
  · intro p z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (h.differentiableAt (punctured.mem_nhds
      (show (mode 1 p.1,z) ∈ nonzero from ⟨active _ _,hz⟩))).comp z
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
  intro p z hz
  have hu : Continuous (fun a : (Point × Point) × ℂ => (mode 1 a.1.1,a.2)) :=
    (ha.comp continuous_fst).prodMk continuous_snd
  exact ((h.continuousOn.continuousAt (punctured.mem_nhds
    (show (mode 1 p.1,z) ∈ nonzero from ⟨active _ _,hz⟩))).tendsto.comp (hu.tendsto (p,z)))

def correction (h : DifferentiableOn ℂ g nonzero) : Kernels :=
  ⟨(fun p => 2 * mode 1 p.2 * dslope (fun b => g (mode 1 p.1,b))
    (mode 1 p.1) (mode 1 p.2)),(continuous_const.mul
      ((fourier 1).continuous.comp continuous_snd)).mul (quotient_continuous h)⟩

lemma correction_value (h : DifferentiableOn ℂ g nonzero) (x y : Point) :
    (mode 1 y - mode 1 x) * correction h (x,y) =
      2 * mode 1 y * (g (mode 1 x,mode 1 y) - g (mode 1 x,mode 1 x)) := by
  simp only [correction,ContinuousMap.coe_mk]
  rw [mul_left_comm,← smul_eq_mul (mode 1 y - mode 1 x),sub_smul_dslope]

lemma correction_formula (h : DifferentiableOn ℂ g nonzero)
    (hg : ∀ z, z ≠ 0 → g (z,z) = 1) (x y : Point) :
    (mode 1 y - mode 1 x) * correction h (x,y) =
      2 * mode 1 y * (g (mode 1 x,mode 1 y) - 1) := by
  rw [correction_value,hg _ (active _ _)]

lemma Kernels.unique {c d : Kernels}
    (h : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) = (mode 1 y - mode 1 x) * d (x,y)) :
    c = d := by
  ext ⟨x,y⟩
  have he : (fun z => c (x,z)) =ᵐ[law] (fun z => d (x,z)) := by
    filter_upwards [law.ae_ne x] with z hz
    exact mul_left_cancel₀ (sub_ne_zero.mpr (mode_injective.ne hz)) (h x z)
  exact congrFun (Measure.eq_of_ae_eq he (c.continuous.comp
    (continuous_const.prodMk continuous_id)) (d.continuous.comp
      (continuous_const.prodMk continuous_id))) y

end Kpz.Profile.UniformColour.Certificate.Square.Circle
