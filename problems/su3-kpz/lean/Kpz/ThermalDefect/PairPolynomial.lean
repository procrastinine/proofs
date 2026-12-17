import Kpz.ThermalDefect.AdjacentTrace
import Kpz.ThermalState.FusionSlotGate

/-!
# The two degree-two pencils at the edge of the strip

The ordered gate and its conjugate are determined by their common
quadratic and linear coefficients and their value at zero. This gives
the same similarity for every complex physical shift.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}



open Kpz.Profile Kpz.Profile.Scatter
variable {ν σ : Type} [Fintype ν] [DecidableEq ν] [Fintype σ] [DecidableEq σ]
  {a s b m : ℕ}

open Kpz.ThermalState.Fusion

namespace Slots

variable [Nonempty ι] [Nonempty κ] [Nonempty μ] [Nonempty ν] [Nonempty σ]
    {c r : ℕ}


def fundamental (R : RectangleModule ι d a s) (z : ℂ) : Term ι d :=
  Scatter.flatten (spectralFactor R.centered z 0)

omit [NeZero d] [Nonempty ι] [Nonempty κ] in
lemma first (A : Matrix (Fin d) (Fin d) (Mat ι)) (z : ℂ) :
    gA κ (Scatter.flatten (spectralFactor A z 0)) =
      Scatter.flatten (spectralFactor ((auxHom ι κ).mapMatrix A) z 0) := by
  simp only [spectralFactor,map_add,map_smul,map_one]
  congr 2

omit [NeZero d] [Nonempty ι] [Nonempty κ] in
lemma second (A : Matrix (Fin d) (Fin d) (Mat κ)) (z : ℂ) :
    gB ι (Scatter.flatten (spectralFactor A z 0)) =
      Scatter.flatten (spectralFactor ((siteHom ι κ).mapMatrix A) z 0) := by
  simp only [spectralFactor,map_add,map_smul,map_one]
  congr 2
  ext ⟨⟨x,y⟩,i⟩ ⟨⟨x',y'⟩,j⟩
  rw [gB_apply,Scatter.flatten_apply,Scatter.flatten_apply,mul_comm]
  rfl

omit [NeZero d] [Nonempty ι] [Nonempty κ] in
lemma tensor (A : RectangleModule ι d a s) (B : RectangleModule κ d b m) (z : ℂ) :
    gA κ (fundamental A z) * gB ι (fundamental B z) = pencilMatrix (A.tensorPencil B) z := by
  rw [fundamental,fundamental,first,second,← map_mul,RectangleModule.tensorPencil,
    pencil_product]

omit [NeZero d] [Nonempty ι] [Fintype ι] in
lemma translate (A : Matrix (Fin d) (Fin d) (Mat ι)) (z v : ℂ) :
    spectralFactor A (z+Complex.I*v) 0 = spectralFactor (A + v • 1) z 0 := by
  simp only [spectralFactor,zero_add,smul_add,smul_smul,add_smul]
  abel

variable (R : RectangleModule ι d a s)

def shifted (t : ℝ) (z : ℂ) :=
  gA ι (fundamental R (z+tip*t)) * gB ι (fundamental R (z-tip*t))

def unitaryPencil (t : ℝ) : Pencil (Fin d) (Mat (ι × ι)) :=
  ⟨R.pairZ,R.fusionConstant t⟩

omit [NeZero d] [Nonempty ι] in
lemma shifted_eq (t : ℝ) (z : ℂ) :
    shifted R t z = pencilMatrix ⟨R.pairZ,R.shiftedConstant t⟩ z := by
  rw [shifted,fundamental,fundamental,first,second,← map_mul,
    show z+tip*t = z+Complex.I*((t:ℂ)/2) by unfold tip;ring,
    show z-tip*t = z+Complex.I*(-((t:ℂ)/2)) by unfold tip;ring,
    translate,translate,spectral_product,zero_add]
  have he : R.pairA + ((t:ℂ)/2) • 1 + (R.pairB + (-((t:ℂ)/2)) • 1) = R.pairZ := by
    rw [add_add_add_comm,neg_smul,add_neg_cancel,add_zero,RectangleModule.pairZ]
  rw [pencilMatrix,← he]
  rfl

lemma endpoint (ha₀ : 1 ≤ a) (ha : a < d) :
    unitaryPencil R 1 = R.adjacentPencil := by
  rw [unitaryPencil,RectangleModule.adjacentPencil,Scatter.pencil,
    R.plus_minus_sum,R.plus_minus_product ha₀ ha]


omit [NeZero d] [Nonempty ι] in
lemma pencil_expand (X : Matrix (Fin d) (Fin d) (Mat ι)) (Y : Matrix (Fin d) (Fin d) (Mat ι))
    (z : ℂ) :
    pencilMatrix ⟨X,Y⟩ z = z^2 • 1 + (z*Complex.I) • Scatter.flatten X -
      Scatter.flatten Y := by
  simp only [pencilMatrix,map_sub,map_add,map_smul,map_one]

lemma interior (ha₀ : 1 ≤ a) (ha : a < d) {t : ℝ} (ht : |t| < 1) :
    ∃ U : Mat (ι × ι), IsUnit U ∧ ∀ z,
      Wire U (pencilMatrix (unitaryPencil R t) z) (shifted R t z) := by
  have ht' : |(t:ℂ).re| < 1 := ht
  have hP := R.exchange_posDef ha₀ ha ht'
  have hV : (auxHom (ι × ι) (Fin d) (R.exchangeMatrix ha₀ ha ht')).PosDef :=
    hP.kronecker Matrix.PosDef.one
  let D := CFC.sqrt (R.exchangeMatrix ha₀ ha ht')
  let W := auxHom (ι × ι) (Fin d) D
  have hl : W * Scatter.flatten R.pairZ = Scatter.flatten R.pairZ * W := by
    unfold W D
    rw [← sqrt_lift hP]
    exact ((R.exchange_commutes ha₀ ha ht').cfcₙ_nnreal NNReal.sqrt).eq
  have hc : W * Scatter.flatten (R.shiftedConstant t) =
      Scatter.flatten (R.fusionConstant t) * W := by
    unfold W D
    rw [← sqrt_lift hP, R.shiftedConstant_eq ha.le, RectangleModule.fusionConstant,
      AlgEquiv.apply_symm_apply,Matrix.mul_neg,Matrix.neg_mul,fusion_similarity (t:=t) hV
        (R.exchange_commutes ha₀ ha ht') (R.total_hermitian ha.le) (R.anticommutation ha.le)
        (R.total_gap ha₀ ha) ht (R.exchange_transport ha₀ ha ht')]
  refine ⟨D,sqrt_unit hP,fun z => ?_⟩
  change _ * W = W * _
  rw [shifted_eq,unitaryPencil,pencil_expand,pencil_expand,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,hc,hl]

lemma approaching (ha₀ : 1 ≤ a) (ha : a < d) :
    Tendsto (fun t => pencilMatrix (unitaryPencil R t)) (𝓝[<] (1:ℝ))
      (𝓝 (pencilMatrix R.adjacentPencil)) := by
  rw [← endpoint R ha₀ ha]
  apply tendsto_pi_nhds.mpr
  intro z
  simp only [unitaryPencil,pencil_expand,RectangleModule.fusionConstant,AlgEquiv.apply_symm_apply]
  exact tendsto_const_nhds.sub (R.numerator_limit ha₀ ha).neg

end Slots
end Kpz.ThermalDefect
