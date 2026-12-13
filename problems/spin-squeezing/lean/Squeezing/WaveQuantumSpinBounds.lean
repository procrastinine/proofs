module

public import Squeezing.WaveQuantumSpinFlow

@[expose] public section

/-!
# Local comparison inequalities for spin equations
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open NormedSpace
open Complex (I)
variable {ι : Type*} [Fintype ι] {T : Type*} [NormedRing T] [NormedAlgebra ℂ T]
local instance : NormedAlgebra ℝ T := NormedAlgebra.restrictScalars ℝ ℂ T
open WaveLocalization
variable {G U : Bonds ι} {A B : Spins ι T}
variable {F : ι → ι → ℝ} {W : ι → ℝ} {K M P : ℝ}

def Majorized (G : Bonds ι) (F : ι → ι → ℝ) (K : ℝ) : Prop :=
  ∀ a i j, |G a i j| ≤ K*F i j

def UnitBall (A : Spins ι T) := ∀ i a, ‖A i a‖ ≤ 1

structure Profile (F : ι → ι → ℝ) (W : ι → ℝ) (P : ℝ) : Prop where
  positive : ∀ i, 0 < W i
  nonneg : ∀ i j, 0 ≤ F i j
  cost : 0 ≤ P
  rows : ∀ i, ∑ j, F i j*(W i+W j) ≤ P*W i

theorem norm_jordan (u v : T) : ‖jordan u v‖ ≤ ‖u‖*‖v‖ := by
  rw [jordan,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  have he := (norm_add_le _ _).trans (add_le_add (norm_mul_le u v) (norm_mul_le v u))
  linarith only [he]

theorem norm_jordan_sub {u v w z : T} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖jordan u v - jordan w z‖ ≤ ‖u-w‖+‖v-z‖ := by
  have he : jordan u v - jordan w z = jordan (u-w) v + jordan w (v-z) := by
    simp only [jordan,sub_mul,mul_sub,smul_sub,smul_add]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_jordan _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    ((norm_jordan _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw)))

theorem jordan_bracket (u v w : T) :
    bracket (jordan u v) w = jordan (bracket u w) v + jordan u (bracket v w) := by
  rw [jordan,bracket_linear,jordan,jordan,←smul_add]
  simp only [bracket,add_mul,mul_add,sub_mul,mul_sub,mul_assoc]
  abel_nf

theorem norm_jordan_bracket {u v : T} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (w : T) :
    ‖bracket (jordan u v) w‖ ≤ ‖bracket u w‖+‖bracket v w‖ := by
  rw [jordan_bracket]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_jordan _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
    ((norm_jordan _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)))

theorem edge_difference {u v w z : T} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (g h : ℝ) :
    ‖(g:ℂ) • jordan u v - (h:ℂ) • jordan w z‖ ≤
      |g| * (‖u-w‖+‖v-z‖)+|g-h| := by
  rw [show (g:ℂ) • jordan u v - (h:ℂ) • jordan w z =
    (g:ℂ) • (jordan u v-jordan w z) + ((g-h:ℝ):ℂ) • jordan w z by
      rw [Complex.ofReal_sub,sub_smul,smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_jordan_sub hv hw) (abs_nonneg _))
    (mul_le_of_le_one_right (abs_nonneg _) ((norm_jordan _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hz)))

omit [NormedAlgebra ℂ T] in
theorem Profile.sum (h : Profile F W P) {g : ι → T} {i : ι} {L : ℝ} (hl : 0 ≤ L)
    (hm : ∀ j, ‖g j‖ ≤ L*(F i j*(W i+W j))) :
    ‖∑ j, g j‖ ≤ L*P*W i := by
  rw [mul_assoc]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.rows i) hl)
  rw [mul_sum]
  exact sum_le_sum (fun j _ => hm j)

theorem force_difference (h : Profile F W P) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hg : Majorized G F K)
    (hc : ∀ a i j, |G a i j-U a i j| ≤ K*F i j*(W i+W j))
    (ha : UnitBall A) (hb : UnitBall B) (hw : ∀ i a, ‖A i a-B i a‖ ≤ M*W i)
    (a b : Axis) (i : ι) :
    ‖force G A a b i-force U B a b i‖ ≤ K*(M+1)*P*W i := by
  rw [force,force,←sum_sub_distrib]
  apply h.sum (by positivity)
  intro j
  apply (edge_difference (ha j b) (hb i a) (hb j b) (G b i j) (U b i j)).trans
  apply (add_le_add (mul_le_mul (hg _ _ _) (add_le_add (hw i a) (hw j b))
    (by positivity) (mul_nonneg hk (h.nonneg _ _))) (hc b i j)).trans
  exact le_of_eq (by ring)

theorem force_bracket (h : Profile F W P) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hg : Majorized G F K) (ha : UnitBall A) (v : T)
    (hw : ∀ i a, ‖bracket (A i a) v‖ ≤ M*W i) (a b : Axis) (i : ι) :
    ‖bracket (force G A a b i) v‖ ≤ K*M*P*W i := by
  rw [force,bracket_sum]
  apply h.sum (by positivity)
  intro j
  rw [bracket_linear,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul (hg b i j) ((norm_jordan_bracket (ha i a) (ha j b) v).trans
    (add_le_add (hw i a) (hw j b))) (norm_nonneg _) (mul_nonneg hk (h.nonneg _ _))).trans
  exact le_of_eq (by ring)

theorem velocity_difference (h : Profile F W P) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hg : Majorized G F K)
    (hc : ∀ a i j, |G a i j-U a i j| ≤ K*F i j*(W i+W j))
    (ha : UnitBall A) (hb : UnitBall B) (hw : ∀ i a, ‖A i a-B i a‖ ≤ M*W i)
    (i : ι) (a : Axis) :
    ‖velocity G A i a-velocity U B i a‖ ≤ 2*K*(M+1)*P*W i := by
  rw [velocity,velocity,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add
    (force_difference h hk hm hg hc ha hb hw _ _ i)
    (force_difference h hk hm hg hc ha hb hw _ _ i)).trans (le_of_eq (by ring)))

theorem velocity_bracket (h : Profile F W P) (hk : 0 ≤ K) (hm : 0 ≤ M)
    (hg : Majorized G F K) (ha : UnitBall A) (v : T)
    (hw : ∀ i a, ‖bracket (A i a) v‖ ≤ M*W i) (i : ι) (a : Axis) :
    ‖bracket (velocity G A i a) v‖ ≤ 2*K*M*P*W i := by
  have he (x y : T) : bracket (x-y) v = bracket x v-bracket y v := by
    rw [bracket,bracket,bracket,sub_mul,mul_sub]
    abel
  rw [velocity,he]
  exact (norm_sub_le _ _).trans ((add_le_add (force_bracket h hk hm hg ha v hw _ _ i)
    (force_bracket h hk hm hg ha v hw _ _ i)).trans (le_of_eq (by ring)))

end Spin
end Squeezing.WaveQuantum
