import Kpz.ThermalPressure.GapProbe
import Kpz.ThermalPressure.LazyCellPaired

/-!
# Matrices of adjoint type on a pair of registers

The gap of a gate is tested on the images of the total spin under linear maps
that commute with rotations. For a fixed component of the spin these images
form a linear space. The average of a gate over its site maps this space into
itself. On this space the commutator with the total spin, coupled to a site,
has a norm that is a fixed multiple of the norm of the matrix.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalPressure.Kernel

section Class
variable {α : Type} [Fintype α] [DecidableEq α] {d N : ℕ}

/-- The images of a matrix under all linear maps that commute with the given generators. -/
def Charged (A : Fin N → Mat α) (Q : Mat α) : Submodule ℂ (Mat α) where
  carrier := {X | ∃ F : Module.End ℂ (Mat α), (∀ i Y, F (adM (A i) Y) = adM (A i) (F Y)) ∧ F Q = X}
  add_mem' := by
    rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩
    exact ⟨F+G,fun i Y => by rw [LinearMap.add_apply,hF,hG,← map_add,← LinearMap.add_apply],rfl⟩
  zero_mem' := ⟨0,fun i Y => by rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero],rfl⟩
  smul_mem' := by
    rintro z _ ⟨F,hF,rfl⟩
    exact ⟨z•F,fun i Y => by rw [LinearMap.smul_apply,hF,← map_smul,← LinearMap.smul_apply],rfl⟩

lemma adjoint_gap_iff {R : Gate α d} {A : Fin N → Mat α} {U : ℝ} :
    HalfLine.AdjointGap R A U ↔ ∀ Q ∈ Submodule.span ℂ (Set.range A), ∀ X ∈ Charged A Q,
      normalizedHS X ≤ U * normalizedHS (HalfLine.defect R X) := by
  constructor
  · rintro h Q hQ _ ⟨F,hF,rfl⟩
    exact h F hF Q hQ
  · intro h F hF Q hQ
    exact h Q hQ _ ⟨F,hF,rfl⟩

/-- The gate of the inverse matrix. -/
def opposite (M : Gate α d) : Gate α d where
  R := M.Rᴴ
  unit_left := by rw [conjTranspose_conjTranspose]; exact M.unit_right
  unit_right := by rw [conjTranspose_conjTranspose]; exact M.unit_left

/-- A register matrix after it is conjugated by a gate and averaged over the site. -/
def transport (M : Gate α d) : Module.End ℂ (Mat α) := Quadratic.singleton (opposite M)

lemma transport_eq (M : Gate α d) (X : Mat α) :
    transport M X = trR (M.R * auxHom α (Fin d) X * M.Rᴴ) := by
  rw [transport,HalfLine.singleton_formula,opposite,conjTranspose_conjTranspose]

/-- The average of a gate with conserved spin preserves the class. -/
lemma transport_charged {M : Gate α d} {A : Fin N → Mat α} {P : Fin N → One d} {Q X : Mat α}
    (h : ∀ i, Commute M.R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)))
    (hX : X ∈ Charged A Q) : transport M X ∈ Charged A Q := by
  obtain ⟨F,hF,rfl⟩ := hX
  have h' (i : Fin N) : Commute (opposite M).R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)) := by
    change M.Rᴴ * _ = _ * M.Rᴴ
    set T := auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)
    have hc : M.R * T = T * M.R := (h i).eq
    calc
      _ = M.Rᴴ * (T * M.R) * M.Rᴴ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc T,M.unit_right,Matrix.mul_one]
      _ = (M.Rᴴ * M.R) * T * M.Rᴴ := by rw [← hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [M.unit_left,Matrix.one_mul]
  exact ⟨transport M * F,fun i Y => by
    rw [mul_apply_eq_comp,mul_apply_eq_comp,hF]
    exact HalfLine.OddCell.single_covariant h' i _,rfl⟩

lemma transport_small [NeZero d] [Nonempty α] (M : Gate α d) (X : Mat α) :
    normalizedHS (transport M X) ≤ normalizedHS X := by
  rw [transport_eq]
  refine (trace_small _).trans_eq ?_
  have h := normalizedHS_conj (U:=M.Rᴴ) (by rw [conjTranspose_conjTranspose,M.unit_left])
    (auxHom α (Fin d) X)
  rw [conjTranspose_conjTranspose] at h
  rw [h,hs_aux]

end Class

section Energy
open RectangleModule
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

include ha₀ ha hs in
/-- The commutator with the total spin on the class of adjoint matrices. -/
theorem spin_energy {Q X : Mat (ι × ι)}
    (hQ : Q ∈ Submodule.span ℂ (Set.range (HalfLine.spins R.chargeTensor)))
    (hX : X ∈ Charged (HalfLine.spins R.chargeTensor) Q) :
    normalizedHS (adM R.totalSpin (auxHom (ι × ι) (Fin d) X)) = Real.sqrt 2 * normalizedHS X := by
  obtain ⟨F,hF,rfl⟩ := hX
  have hb := (HalfLine.OddCell.paired_brackets R ha₀ ha hs 0 0 (by norm_num)).1
  have hp := R.chargeTensor_covariant ha 0
  have hl := HalfLine.OddCell.spin_laplace hb hp.zero F hF hQ
  have he := HalfLine.OddCell.laplace_energy hp.adj hl
  have hd : R.totalSpin = flatten R.chargeTensor + (chargeCenter d a s:ℂ) • 1 := by
    rw [totalSpin,chargeTensor,map_sub,map_smul,map_one,sub_add_cancel]
  have hc : adM R.totalSpin (auxHom (ι × ι) (Fin d) (F Q)) =
      adM (flatten R.chargeTensor) (auxHom (ι × ι) (Fin d) (F Q)) := by
    rw [hd,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,add_sub_add_right_eq_sub]
  have hd₀ : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hα : (0:ℝ) < Fintype.card (ι × ι) := by exact_mod_cast Fintype.card_pos
  rw [hc]
  refine (sq_eq_sq₀ (normalizedHS_nonneg _) (by positivity [normalizedHS_nonneg (F Q)])).mp ?_
  rw [mul_pow,Real.sq_sqrt (by norm_num),normalizedHS,normalizedHS,div_pow,div_pow,he,
    Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),Fintype.card_prod (ι × ι),
    Fintype.card_fin]
  push_cast
  have h₂ : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod]
  push_cast
  field_simp

lemma spin_commute (u t : ℝ) (ht : |t| ≤ 1) (i : Fin (d*d)) :
    Commute (R.pairedAsGate ha₀ ha hs u t ht).R (auxHom (ι × ι) (Fin d) (HalfLine.spins R.chargeTensor i) +
      siteHom (ι × ι) (Fin d) (HalfLine.spins (definingSite d) i)) :=
  HalfLine.OddCell.tensor_turn (HalfLine.OddCell.paired_brackets R ha₀ ha hs u t ht).2 i

include ha in
/-- The average of the total spin over the site is a number. -/
lemma spin_average : trR R.totalSpin = (chargeCenter d a s:ℂ) • 1 := by
  have hd : R.totalSpin = flatten R.chargeTensor + (chargeCenter d a s:ℂ) • 1 := by
    rw [totalSpin,chargeTensor,map_sub,map_smul,map_one,sub_add_cancel]
  have hz : trR (flatten R.chargeTensor) = 0 := by
    rw [trace_blocks]
    have h : ∑ x, Mixed.entry x x (flatten R.chargeTensor) = ∑ x, R.chargeTensor x x := rfl
    rw [h,(R.chargeTensor_covariant ha 0).zero,smul_zero]
  rw [hd,trR_add,hz,zero_add,trR_smul,← map_one (auxHom (ι × ι) (Fin d)),trace_aux]

end Energy

end Kpz.ThermalPressure.Kernel
