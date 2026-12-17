import Kpz.ThermalCorrected.OpenSlope
import Kpz.ThermalDefect.Steps
import Kpz.ThermalDefect.Bidisk

/-!
# A complex perturbation along an affine family of real Gibbs interactions
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

open Kpz.Yangian.Thermodynamic Metric
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] (η θ : Bond d) (A B : ℂ → Term α d)

/-- The fixed end of an interval with one extra register. -/
def inserted (η : Bond d) (X : Term α d) (n : ℕ) :=
  free η α n + thA (0 : Fin (n+1)) X

def numerator (n : ℕ) (z w : ℂ) :=
  partition (inserted η (A w) n + z • inserted θ (B w) n) 1 / partition (free η α n) 1

lemma ratio_site (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (H K : Obs d n) :
    partition (siteHom α _ K) 1 / partition (siteHom α _ H) 1 =
      partition K 1 / partition H 1 := by
  rw [← Auxiliary.normalizer,← Auxiliary.normalizer H K,relative,weight_siteHom,weight_siteHom,
    ← map_mul,gibbs_hom,relative]

lemma open_register (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (x : ℝ) :
    openPartition η θ n x =
    partition (free (affineBond η θ x) α n) 1 / partition (free η α n) 1 := by
  rw [openPartition,← affineBond_HZ,free,free,ratio_site]

omit [Nonempty α] in
lemma inserted_affine (n : ℕ) (x : ℝ) (X Y : Term α d) :
    inserted η X n + (x:ℂ) • inserted θ Y n =
    inserted (affineBond η θ x) (X + (x:ℂ) • Y) n := by
  rw [inserted,inserted,inserted,free,free,free,affineBond_HZ,map_add,map_smul,
    map_add,map_smul,smul_add]
  abel

lemma quotients_real (n : ℕ) (x : ℝ) (w : ℂ) :
    quotients (numerator η θ A B) (openPartition η θ) n (x,w) =
      single (affineBond η θ x) 1 (A w + (x:ℂ) • B w) n := by
  simp only [quotients,numerator,inserted_affine,open_register η θ α]
  exact div_div_div_cancel_right₀ (partition_ne_zero _ 1 (free_herm (α:=α) (n:=n) η)) _ _

omit [Nonempty α] in
lemma inserted_bound (X : Term α d) (n : ℕ) :
    ‖inserted η X n‖ ≤ n * ‖η.h‖ + ‖X‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_siteHom α _).trans (open_norm η n)) (term_norm _ _))

theorem controlled_bound {w : ℂ} {K : ℝ} (hk : 0 ≤ K)
    (h : ‖A w‖ + ‖B w‖ ≤ K) (hn : 1 ≤ n) :
    Differentiable ℂ (fun z => numerator η θ A B n z w) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖numerator η θ A B n z w‖ ≤
        Real.exp (‖η.h‖ + ‖η.h‖ + ‖θ.h‖ + K) ^ n := by
  refine ⟨(shift_partition_entire (inserted η (A w) n) (inserted θ (B w) n)).div_const _,?_⟩
  intro z hz
  rw [← Real.exp_nat_mul]
  refine (partition_ratio_cost (free_herm η) _).trans (Real.exp_le_exp.mpr ?_)
  have h₀ : ‖free η α n‖ ≤ n * ‖η.h‖ := (norm_siteHom α _).trans (open_norm η n)
  have h₁ := inserted_bound η (A w) n
  have h₂ := (norm_smul_le z (inserted θ (B w) n)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (inserted_bound θ (B w) n))
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hc' : K ≤ n*K := le_mul_of_one_le_left hk (by exact_mod_cast hn)
  linarith only [h₀,h₃,h,hc']

theorem controlled {s : Set ℂ} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ w ∈ s, ‖A w‖ + ‖B w‖ ≤ K) : Controlled s (numerator η θ A B) := by
  let C := ‖η.h‖ + ‖η.h‖ + ‖θ.h‖ + K
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨Real.exp C,Real.one_le_exp hc,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn w hw
  exact controlled_bound η θ A B hk (h w hw) hn

omit [Nonempty α] in
lemma inserted_differentiable {s : Set ℂ} (ha : DifferentiableOn ℂ A s) (n : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => inserted η (A p.2) n) (Set.univ ×ˢ s) := by
  have h₁ : DifferentiableOn ℂ (fun p : ℂ × ℂ => A p.2) (Set.univ ×ˢ s) :=
    ha.comp differentiable_snd.differentiableOn (fun _ h => h.2)
  exact (differentiable_const (free η α n)).differentiableOn.add
    ((thA (α:=α) (d:=d) (0 : Fin (n+1))).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn h₁)

omit [Nonempty α] in
lemma numerator_differentiable {s : Set ℂ} (ha : DifferentiableOn ℂ A s)
    (hb : DifferentiableOn ℂ B s) (n : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => numerator η θ A B n p.1 p.2) (Set.univ ×ˢ s) := by
  let H := fun p : ℂ × ℂ => inserted η (A p.2) n + p.1 • inserted θ (B p.2) n
  have hh : DifferentiableOn ℂ H (Set.univ ×ˢ s) := (inserted_differentiable η A ha n).add
    (differentiable_fst.differentiableOn.smul (inserted_differentiable θ B hb n))
  have he : DifferentiableOn ℂ (fun p : ℂ × ℂ => weight (H p) 1) (Set.univ ×ˢ s) := by
    simp only [weight,one_smul]
    exact (show Differentiable ℂ (NormedSpace.exp (𝔸 := Joint α d (n+1))) from fun z =>
      (NormedSpace.exp_analytic z).differentiableAt).comp_differentiableOn hh.neg
  have ht : DifferentiableOn ℂ (fun p => partition (H p) 1) (Set.univ ×ˢ s) :=
    (Matrix.traceLinearMap _ ℂ ℂ).toContinuousLinearMap.differentiable.comp_differentiableOn he
  simp only [numerator,div_eq_mul_inv]
  exact ht.mul (differentiable_const _).differentiableOn

end Kpz.ThermalDefect
