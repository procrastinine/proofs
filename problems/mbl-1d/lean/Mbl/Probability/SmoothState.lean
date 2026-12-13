module

public import Mbl.Probability.SmoothLevel
public import Mbl.Probability.Quasimode
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local smooth normalized eigenvectors

At a simple eigenvalue some column of the characteristic adjugate is
nonzero. Following this column and normalizing it constructs a smooth
state without requiring any regularity of the other eigenvalues.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter
open scoped Topology ContDiff

namespace Mbl.Probability

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {x : E} {n : ℕ∞ω}

namespace Packet

variable {v : E → ι → ℂ}

theorem contDiffAt_size (hv : ∀ i, ContDiffAt ℝ n (fun y => v y i) x) (hx : v x ≠ 0) :
    ContDiffAt ℝ n (fun y => size (v y)) x := by
  have hh : ContDiffAt ℝ n (fun y => star (v y) ⬝ᵥ v y) x := by
    have hs (i : ι) : ContDiffAt ℝ n (fun y => star (v y i)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp x (hv i)
    simp only [dotProduct, Pi.star_apply]
    fun_prop
  have hr : ContDiffAt ℝ n (fun y => size (v y) ^ 2) x := by
    have hc : ContDiffAt ℝ n (fun y => (star (v y) ⬝ᵥ v y).re) x :=
      Complex.reCLM.contDiff.contDiffAt.comp x hh
    simpa only [dot_self, ← Complex.ofReal_pow, Complex.ofReal_re] using hc
  simpa only [Real.sqrt_sq (size_nonneg _)] using hr.sqrt (pow_ne_zero _ (size_pos hx).ne')

theorem contDiffAt_normalized (hv : ∀ i, ContDiffAt ℝ n (fun y => v y i) x)
    (hx : v x ≠ 0) (i : ι) : ContDiffAt ℝ n (fun y => normalized (v y) i) x := by
  have h : ContDiffAt ℝ n (fun y => (size (v y) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_size hv hx)
  exact (h.inv (Complex.ofReal_ne_zero.mpr (size_pos hx).ne')).mul (hv i)

end Packet

open Packet

namespace HasLevels

variable [DecidableEq ι] {A : E → Matrix ι ι ℂ} {f : E → ι → ℝ}

lemma contDiffAt_adjugate (ha : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) (i j : ι) :
    ContDiffAt ℝ n (fun y => (A y).adjugate i j) x := by
  simp only [adjugate_apply]
  refine contDiffAt_det (A := fun y => (A y).updateRow j (Pi.single i 1)) ?_
  intro k l
  by_cases he : k = j
  · simp only [he, updateRow_self]
    exact contDiffAt_const
  · simp only [updateRow_ne he]
    exact ha _ _

lemma adjugate_eigen {H : Matrix ι ι ℂ} {e : ι → ℝ} (h : HasLevels H e) (a j : ι) :
    H *ᵥ (shift H (e a)).adjugate.col j =
      (e a : ℂ) • (shift H (e a)).adjugate.col j := by
  let X := shift H (e a)
  have hz : X *ᵥ X.adjugate.col j = 0 := by
    funext i
    change (X * X.adjugate) i j = 0
    rw [mul_adjugate, show X.det = 0 from h.shift_zero a, zero_smul, Matrix.zero_apply]
  unfold X at hz
  rw [show shift H (e a) = (e a : ℂ) • 1 - H from rfl, sub_mulVec, smul_mulVec,
    one_mulVec, sub_eq_zero] at hz
  exact hz.symm

/-- A local smooth choice at any one simple level. Smoothness is only
required of the entries of the Hamiltonian, and continuity of the selected
label only at the base point. -/
theorem smooth_state [CompleteSpace E] (h : ∀ y, HasLevels (A y) (f y))
    (ha : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) (hn : n ≠ 0)
    (a : ι) (hf : ContinuousAt (fun y => f y a) x)
    (hs : ∀ b, b ≠ a → f x b ≠ f x a) :
    ContDiffAt ℝ n (fun y => f y a) x ∧
    ∃ v : E → ι → ℂ, (∀ i, ContDiffAt ℝ n (fun y => v y i) x) ∧
      (∀ᶠ y in 𝓝 x, star (v y) ⬝ᵥ v y = 1) ∧
      ∀ y, A y *ᵥ v y = (f y a : ℂ) • v y := by
  have he := contDiffAt_level h ha hn a hf hs
  let M := fun y => shift (A y) (f y a)
  have hm : ∃ j, (M x).adjugate.col j ≠ 0 := by
    by_contra! h₀
    apply (h x).shift_adjugate_ne a hs
    ext i j
    exact congrFun (h₀ j) i
  obtain ⟨j,hj⟩ := hm
  let v := fun y => (M y).adjugate.col j
  have hv (i) : ContDiffAt ℝ n (fun y => v y i) x :=
    contDiffAt_adjugate (A := M) (contDiffAt_shift ha he) i j
  refine ⟨he, fun y => normalized (v y), contDiffAt_normalized hv hj, ?_, ?_⟩
  · have hc : ContinuousAt v x := continuousAt_pi.mpr fun i => (hv i).continuousAt
    filter_upwards [hc.eventually_ne hj] with y hy
    rw [dot_self, size_normalized hy]
    simp
  · intro y
    have h₁ : A y *ᵥ v y = (f y a : ℂ) • v y := (h y).adjugate_eigen a j
    simp only [normalized, mulVec_smul, h₁]
    rw [smul_comm]

end HasLevels

end Mbl.Probability
