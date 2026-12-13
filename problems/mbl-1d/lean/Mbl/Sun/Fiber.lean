module

public import Mbl.Sun.Jump

/-!
# Random Hamiltonians with a boundary condition

All boundary conditions can use the same random fields. Two old
Hamiltonians give the spin-up and spin-down blocks. The coupling can
depend on every earlier field.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator

structure Fiber (Ω ι : Type*) [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] where
  H : Ω → Matrix ι ι ℂ
  measurable : StronglyMeasurable H
  herm : ∀ x, (H x).IsHermitian

namespace Fiber

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {D : Bool → Matrix ι ι ℂ} {V : Matrix (ι × Bool) (ι × Bool) ℂ}
    (A : Bool → Fiber Ω ι) {Z : Matrix ι ι ℂ}
    {W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ}

def first (hD : ∀ s, (D s).IsHermitian) (hV : Reverses V) : Fiber ℝ (ι × Bool) where
  H := join D V
  measurable := join_fixed_measurable D V
  herm := join_hermitian hD hV

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_blocks :
    Continuous (blockDiagonal : (Bool → Matrix ι ι ℂ) → Matrix (ι × Bool) (ι × Bool) ℂ) := by
  apply continuous_matrix
  intro i j
  by_cases he : i.2 = j.2
  · simp only [blockDiagonal_apply, he, ite_true]
    exact (continuous_apply _).matrix_elem _ _
  · simp only [blockDiagonal_apply, he, ite_false]
    exact continuous_const

def append (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x)) :
    Fiber (Ω × ℝ) (ι × Bool) where
  H x := join (fun s => (A s).H x.1) (W x.1) x.2
  herm x := join_hermitian (fun s => (A s).herm x.1) (hW x.1) x.2
  measurable := by
    have hb : StronglyMeasurable (fun x : Ω × ℝ => fun s => (A s).H x.1) :=
      by
        let : MeasurableSpace (Matrix ι ι ℂ) := borel _
        let : BorelSpace (Matrix ι ι ℂ) := ⟨rfl⟩
        apply Measurable.stronglyMeasurable
        exact measurable_pi_iff.mpr fun s =>
          ((A s).measurable.comp_measurable measurable_fst).measurable
    have hi : StronglyMeasurable (fun x : Ω × ℝ => (x.2 : ℂ)) :=
      Complex.continuous_ofReal.comp_stronglyMeasurable measurable_snd.stronglyMeasurable
    exact ((continuous_blocks.comp_stronglyMeasurable hb).add
      (hm.comp_measurable measurable_fst)).add (hi.smul stronglyMeasurable_const)

variable [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {ρ w v c r b : ℝ}

def increase (A : Bool → Fiber Ω ι) (Z : Matrix ι ι ℂ)
    (W : Ω → Matrix (ι × Bool) (ι × Bool) ℂ) (r c w v : ℝ) (x : Ω × ℝ) : ℝ :=
  jump (fun s => (A s).H x.1) Z (W x.1) r c w v x.2

set_option maxHeartbeats 700000

theorem increase_integrable (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (hw : 0 < w) (hle : w ≤ r) (c v : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (increase A Z W r c w v) (μ.prod ν) := by
  have hi (s : Bool) := (scaled_integrable (A s).measurable (A s).herm hZ hZZ
    (hw.trans_le hle) c μ).comp_fst (ν := ν)
  let hf := append A hm hW
  exact (integrable_const _).sup ((scaled_integrable hf.measurable hf.herm
    (extend_hermitian hZ) (by rw [← extend_mul, hZZ, extend_one]) hw (c+v)
      (μ.prod ν)).sub (((hi false).add (hi true)).div_const 2))

theorem increase_average (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hle : w ≤ r) (hc : 0 < c) (hv : 0 < v)
    (hi : Integrable (fun x => price ρ w (W x)) μ)
    (hb : (∫ x, price ρ w (W x) ∂μ) ≤ b) :
    (∫ x, increase A Z W r c w v x ∂μ.prod ν) ≤ b / v := by
  have hf := increase_integrable A hm hW hZ hZZ hw hle c v μ ν
  rw [integral_prod _ hf]
  refine (integral_mono hf.integral_prod_left (hi.div_const v) ?_).trans ?_
  · exact fun x => jump_average (D := fun s => (A s).H x) (W := W x) (fun s => (A s).herm x) (hW x) hZ hZZ hν hw hle hc hv
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hb hv.le

theorem scaled_average (hm : StronglyMeasurable W) (hW : ∀ x, Reverses (W x))
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1)
    (hν : BoundedDensity ν ρ) (hw : 0 < w) (hle : w ≤ r) (hc : 0 < c) (hv : 0 < v)
    (hi : Integrable (fun x => price ρ w (W x)) μ)
    (hb : (∫ x, price ρ w (W x) ∂μ) ≤ b)
    {m : ℝ} (prev : ∀ s, (∫ x, scaled ((A s).H x) Z r c ∂μ) ≤ m) :
    (∫ x, scaled ((append A hm hW).H x) (extend Z) w (c+v) ∂μ.prod ν) ≤ m + b / v := by
  let f (s : Bool) (x : Ω) := scaled ((A s).H x) Z r c
  have hj (s : Bool) : Integrable (f s) μ :=
    scaled_integrable (A s).measurable (A s).herm hZ hZZ (hw.trans_le hle) c μ
  let p (x : Ω) := (f false x + f true x) / 2
  have hp : Integrable p μ := ((hj false).add (hj true)).div_const 2
  have he : (∫ x, p x ∂μ) ≤ m := by
    unfold p
    rw [integral_div, integral_add (hj false) (hj true)]
    change ∀ s, (∫ x, f s x ∂μ) ≤ m at prev
    linarith [prev false, prev true]
  have hg := increase_integrable A hm hW hZ hZZ hw hle c v μ ν
  let hs := append A hm hW
  have hnew := scaled_integrable hs.measurable hs.herm (extend_hermitian hZ)
    (by rw [← extend_mul, hZZ, extend_one]) hw (c+v) (μ.prod ν)
  have hprev : Integrable (fun x : Ω × ℝ => p x.1) (μ.prod ν) := hp.comp_fst ν
  refine (integral_mono hnew (hprev.add hg) ?_).trans ?_
  · exact fun x => sub_le_iff_le_add'.mp (le_max_right 0 _)
  · simp only [Pi.add_apply]
    rw [integral_add hprev hg, integral_fun_fst, probReal_univ, one_smul]
    exact add_le_add he (increase_average A hm hW hZ hZZ hν hw hle hc hv hi hb)

end Fiber

end Mbl.Sun
