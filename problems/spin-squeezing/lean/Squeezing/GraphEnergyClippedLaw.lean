module

public import Squeezing.GraphEnergyClippedSwap
public import Squeezing.GraphEnergyClippedCoercive

@[expose] public section

/-!
# Averaging a bond test over spin configurations

Only the squared amplitudes enter the structure factor.
The estimate for the singlet cost will also use the phases.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
variable {ι : Type} [Fintype ι] {ρ : ι → ℝ} {z : ι → Γ → ℝ}


def expect (ρ : ι → ℝ) (f : ι → ℝ) := ∑ x, ρ x * f x

theorem expect_scale (ρ : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    expect ρ (fun x => c*f x) = c*expect ρ f := by
  rw [expect,expect,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expect_div (ρ : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    expect ρ (fun x => f x/c) = expect ρ f/c := by
  simp only [expect,sum_div,mul_div_assoc]

theorem expect_sum {α : Type} [Fintype α] (ρ : ι → ℝ) (f : ι → α → ℝ) :
    expect ρ (fun x => ∑ i, f x i) = ∑ i, expect ρ (fun x => f x i) := by
  simp only [expect,Finset.mul_sum]
  exact sum_comm

theorem expect_add (ρ : ι → ℝ) (f g : ι → ℝ) :
    expect ρ (fun x => f x+g x) = expect ρ f + expect ρ g := by
  simp only [expect,mul_add,sum_add_distrib]

theorem expect_sub (ρ : ι → ℝ) (f g : ι → ℝ) :
    expect ρ (fun x => f x-g x) = expect ρ f - expect ρ g := by
  simp only [expect,mul_sub,sum_sub_distrib]

theorem expect_const (ht : ∑ x, ρ x = 1) (c : ℝ) :
    expect ρ (fun _ => c) = c := by rw [expect,←sum_mul,ht,one_mul]

theorem expect_le (hp : ∀ x, 0 ≤ ρ x) {f g : ι → ℝ} (h : ∀ x, f x ≤ g x) :
    expect ρ f ≤ expect ρ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

def spectrum (ρ : ι → ℝ) (z : ι → Γ → ℝ) (k : Mode Γ) :=
  expect ρ (fun x => intensity (z x) k)

theorem spectrum_valid (hp : ∀ x, 0 ≤ ρ x) (ht : ∑ x, ρ x = 1)
    (hz : ∀ x i, (z x i)^2 = 1/4) : Valid (spectrum ρ z) := by
  refine ⟨fun k => sum_nonneg fun x _ => mul_nonneg (hp x) (intensity_nonneg _ _),?_⟩
  have he (x : ι) : ∑ k, intensity (z x) k = volume Γ/4 := by
    rw [parseval]
    simp only [hz,sum_const,card_univ,nsmul_eq_mul,volume]
    ring
  simpa only [expect_sum,spectrum] using
    ((congrArg (expect ρ) (funext he)).trans (expect_const ht _))

theorem edge_test (ρ : ι → ℝ) (z : ι → Γ → ℝ) (e : Γ) (h : Mode Γ → ℝ) :
    (∑ i, expect ρ (fun x => test e h (z x) i)) =
      2*((∑ k, step e k * h k) * bond (spectrum ρ z) e -
        ∑ k, step e k * h k * spectrum ρ z k) := by
  rw [←expect_sum ρ (fun x i => test e h (z x) i)]
  simp only [test_sum,expect_scale,expect_sub,expect_sum,spectrum,bias,bond]
  ring

theorem edge_square (hp : ∀ x, 0 ≤ ρ x) (ht : ∑ x, ρ x = 1)
    {e : Γ} (he : e ≠ 0) (h : Mode Γ → ℝ) (hz : ∀ x i, |diff e (z x) i| ≤ 1) :
    (∑ i, expect ρ (fun x => (test e h (z x) i)^2)) ≤
      ∑ k, step e k * (h k)^2 * (4*spectrum ρ z k+2) := by
  rw [←expect_sum ρ (fun x i => (test e h (z x) i)^2)]
  refine (expect_le hp fun x => test_square he h (hz x)).trans_eq ?_
  simp only [expect_sum,expect_scale,expect_add,expect_const ht,spectrum]


end Squeezing.GraphEnergy.Clipped
