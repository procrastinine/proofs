import Kpz.ModeExclusion.Grouped

/-!
# Brownian paths at unit time

All two-point inputs here concern single standardized increments.
The covariance of two groups is obtained by summing these identities
before applying compact absolute continuity or remote localization.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


def increment (B : Ω → ℝ → ℝ) (x δ : ℝ) : Ω → ℝ :=
  fun ω => (Real.sqrt (2*δ))⁻¹ * (B ω (x+δ) - B ω x)

def mesh (B : Ω → ℝ → ℝ) (p : ℕ) (x δ : ℝ) (i : Fin p) :=
  increment B (x+(i:ℝ)*δ) δ

/-- The two elementary Gaussian facts used for a Brownian motion
of variance two, on any pair of compact grids. -/
structure BrownianGrid (μ : Measure Ω) (B : Ω → ℝ → ℝ) : Prop where
  standard : ∀ (p : ℕ) (x δ : ℝ), 0 < δ → Standard μ (mesh B p x δ)
  normal : ∀ (x y δ η : ℝ), 0 < δ → 0 < η →
    JointNormal μ (increment B x δ) (increment B y η)

def blockAverage (k : Kernel) (p : ℕ) (δ z : ℝ) :=
  (∑ i : Fin p, ∑ j : Fin p, k δ (z + ((i:ℝ)-(j:ℝ))*δ)) / p

/-- Each observation is one increment on each path. -/
def Realizes (k : Kernel) (μ : Measure Ω) (F B : Ω → ℝ → ℝ) (S T : Set ℝ) : Prop :=
  ∀ (x y δ : ℝ), 0 < δ → x ∈ S → x+δ ∈ S → y ∈ T → y+δ ∈ T →
    (∫ ω, square 1 (increment F x δ ω)*square 1 (increment B y δ ω) ∂μ) = k δ (x-y)

lemma mesh_inside {x δ : ℝ} {p : ℕ} (hd : 0 < δ) (i : Fin p) :
    x+(i:ℝ)*δ ∈ Set.Icc x (x+p*δ) ∧ x+(i:ℝ)*δ + δ ∈ Set.Icc x (x+p*δ) := by
  have hi : (i:ℝ)+1 ≤ p := by exact_mod_cast i.isLt
  have hp := mul_le_mul_of_nonneg_right hi hd.le
  have hn : 0 ≤ (i:ℝ)*δ := by positivity
  simp only [Set.mem_Icc]
  constructor <;> constructor <;> linarith

omit [IsProbabilityMeasure μ] in
lemma variation_integral {p : ℕ} {G J : Fin p → Ω → ℝ}
    (hi : ∀ i j, Integrable (fun ω => square 1 (G i ω)*square 1 (J j ω)) μ) :
    (∫ ω, variation G ω * variation J ω ∂μ) =
      (∑ i : Fin p, ∑ j : Fin p, ∫ ω, square 1 (G i ω)*square 1 (J j ω) ∂μ) / p := by
  have h (ω) : variation G ω * variation J ω = (p:ℝ)⁻¹ *
      ∑ i : Fin p, ∑ j : Fin p, square 1 (G i ω)*square 1 (J j ω) := by
    simp only [variation,Pi.smul_apply,Finset.sum_apply,Function.comp_apply,smul_eq_mul]
    rw [mul_mul_mul_comm,← sq,inv_pow,Real.sq_sqrt (by positivity)]
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
  simp only [h]
  rw [integral_const_mul,← div_eq_inv_mul,integral_finsetSum _
    (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp only [integral_finsetSum _ (fun _ _ => hi _ _)]

omit [IsProbabilityMeasure μ] in
theorem Realizes.block {k : Kernel} {S T : Set ℝ} {F B : Ω → ℝ → ℝ} {x δ : ℝ} {p : ℕ}
    (h : Realizes k μ F B S T) (hd : 0 < δ)
    (hs : Set.Icc x (x+p*δ) ⊆ S) (ht : Set.Icc (0:ℝ) (p*δ) ⊆ T)
    (hf : ∀ i, MemLp (square 1 ∘ mesh F p x δ i) 2 μ)
    (hb : ∀ i, MemLp (square 1 ∘ mesh B p 0 δ i) 2 μ) :
    (∫ ω, variation (mesh F p x δ) ω * variation (mesh B p 0 δ) ω ∂μ) =
      blockAverage k p δ x := by
  rw [variation_integral (fun i j => (hf i).integrable_mul (hb j)),blockAverage]
  refine congrArg (· / (p:ℝ)) <| sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  obtain ⟨ha,hc⟩ := mesh_inside (x:=x) hd i
  obtain ⟨he,hg⟩ := mesh_inside (x:=0) hd j
  apply Eq.trans (h _ _ _ hd (hs ha) (hs hc)
    (ht (by simpa only [zero_add] using he)) (ht (by simpa only [zero_add] using hg)))
  congr 1
  ring

variable {U : Type*} [MeasurableSpace U] {P : Measure U} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ] in
lemma BrownianGrid.square_lift {B : U → ℝ → ℝ} {p : ℕ} {e : Ω → U}
    (h : BrownianGrid P B) (he : MeasurePreserving e μ P)
    (x : ℝ) {δ : ℝ} (hd : 0 < δ) (i : Fin p) :
    MemLp (square 1 ∘ mesh (B ∘ e) p x δ i) 2 μ :=
  (Normal.square_lp ((h.standard p x δ hd).normal i)).comp_measurePreserving he

omit [MeasurableSpace Ω] [MeasurableSpace U] in
lemma variation_comp {B : U → ℝ → ℝ} {e : Ω → U} (p : ℕ) (x δ : ℝ) :
    variation (mesh (B ∘ e) p x δ) = variation (mesh B p x δ) ∘ e := by
  ext ω
  simp [variation,mesh,increment]

end Kpz.ModeExclusion
