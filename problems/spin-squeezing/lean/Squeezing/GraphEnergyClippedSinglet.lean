module

public import Squeezing.GraphEnergyClippedDual
public import Squeezing.GraphSpinSparseDiagonal
public import Squeezing.RadiusExchange

@[expose] public section

/-!
# A swap-odd measurement is bounded by the singlet probability

The vector is arbitrary. Its computational-basis amplitudes may have
unrelated phases.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}


def law (v : Space N) (x : Config N) := ‖v x‖^2

theorem law_nonneg (v : Space N) (x : Config N) : 0 ≤ law v x := sq_nonneg _

theorem law_total (hv : ‖v‖ = 1) : ∑ x, law v x = 1 := by
  rw [show ∑ x, law v x = ‖v‖^2 by rw [EuclideanSpace.norm_sq_eq];rfl,hv,one_pow]

theorem cross_odd (v : Space N) (i j : Fin N) {f : Config N → ℝ}
    (hf : ∀ x, f (sitePerm (Equiv.swap i j) x) = -f x) :
    ∑ x, (v x * conj (permute (Equiv.swap i j) v x)).re * f x = 0 := by
  let p := sitePerm (Equiv.swap i j)
  have he (x : Config N) : permute (Equiv.swap i j) v x = v (p x) := by
    simp only [p,permute_apply,sitePerm,Equiv.symm_swap]
    rfl
  have hp (x : Config N) : p (p x) = x := by
    funext a
    simp only [p,sitePerm,Equiv.symm_swap,Equiv.coe_fn_mk,Equiv.swap_apply_self]
  simp only [he]
  let F := fun x => (v x * conj (v (p x))).re * f x
  have hs : ∑ x, F x = ∑ x, -F x := by
    refine Fintype.sum_equiv p _ _ fun x => ?_
    dsimp only [F]
    rw [hp,show f (p x) = -f x from hf x]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [sum_neg_distrib] at hs
  change ∑ x, F x = 0
  linarith only [hs]

theorem odd_bound (v : Space N) (i j : Fin N) {f : Config N → ℝ}
    (hf : ∀ x, f (sitePerm (Equiv.swap i j) x) = -f x) :
    (expect (law v) f)^2 ≤ 4 * (Radius.separation v i j)^2 *
      expect (law v) (fun x => (f x)^2) := by
  let u := v-permute (Equiv.swap i j) v
  have he : expect (law v) f = ∑ x, (v x * conj (u x)).re * f x := by
    simp only [u,PiLp.sub_apply,map_sub,mul_sub,Complex.sub_re,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq,sub_mul,sum_sub_distrib,cross_odd v i j hf,
      sub_zero,expect,law]
  have hh (x : Config N) : |(v x * conj (u x)).re * f x| ≤ ‖u x‖ * (‖v x‖ * |f x|) := by
    rw [abs_mul,mul_left_comm,←mul_assoc,←Complex.norm_conj (u x),←norm_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)
  rw [he,←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => hh x)) 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖u x‖) (fun x => ‖v x‖ * |f x|)).trans_eq ?_
  rw [Radius.separation_norm,show (v-permute (Equiv.swap i j) v) = u from rfl,
    mul_pow,EuclideanSpace.norm_sq_eq]
  simp only [mul_pow,sq_abs,expect,law]
  ring



def spins (q : Fin N ≃ Γ) (x : Config N) (i : Γ) := axial x (q.symm i)

def structureFactor (q : Fin N ≃ Γ) (v : Space N) := spectrum (law v) (spins q)

omit [Fintype Γ] [AddCommGroup Γ] in
theorem spins_sq (q : Fin N ≃ Γ) (x : Config N) (i : Γ) : (spins q x i)^2 = 1/4 := by
  unfold spins axial GraphSpin.down
  split <;> norm_num

theorem structure_valid (q : Fin N ≃ Γ) (hv : ‖v‖=1) : Valid (structureFactor q v) :=
  spectrum_valid (law_nonneg v) (law_total hv) (spins_sq q)

omit [Fintype Γ] in
theorem spins_swap (q : Fin N ≃ Γ) (x : Config N) (e i : Γ) :
    spins q (sitePerm (Equiv.swap (q.symm i) (q.symm (i+e))) x) =
      switched e (spins q x) i := by
  funext j
  have hu : Equiv.swap (q.symm i) (q.symm (i+e)) (q.symm j) =
      q.symm (Equiv.swap i (i+e) j) := by
    by_cases he : j = i
    · simp [he]
    by_cases hf : j = i+e
    · simp [hf]
    rw [Equiv.swap_apply_of_ne_of_ne (q.symm.injective.ne he) (q.symm.injective.ne hf),
      Equiv.swap_apply_of_ne_of_ne he hf]
  simp only [spins,switched,axial,GraphSpin.down,sitePerm,Equiv.symm_swap,
    Equiv.coe_fn_mk,hu]

end Squeezing.GraphEnergy.Clipped
