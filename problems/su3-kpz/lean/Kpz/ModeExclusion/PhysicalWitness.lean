import Kpz.ModeExclusion.MarkLimit
import Kpz.ModeExclusion.ProbeNorm

/-!
# A finite-scale form of the scalar test

The only scalar time estimate is the displacement of a single explicit
trace-Hilbert-space vector. Scale and observation limits are ordered.
No joint convergence of scalar charges with the spin field is used.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


/-- The microscopic scale `N` tends to infinity first, then the number of blocks `M`. -/
def spatialLimit : Filter (ℕ × ℕ) := atTop.curry atTop

lemma spatialLimit_of_tendsto {E : Type*} [TopologicalSpace E] {x : E} {f : ℕ → ℕ → E}
    (h : ∀ᶠ M in atTop, Tendsto (f M) atTop (𝓝 x)) :
    Tendsto (fun p => f p.1 p.2) spatialLimit (𝓝 x) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  rw [spatialLimit,eventually_curry_iff]
  filter_upwards [h] with M hM
  exact hM.eventually (eventually_mem_set.mpr hs)

def forward (v : Hs d) (N t : ℕ) := (swapBond d).U ((N:ℝ)^3*t) v

/-- Scalar conservation across many observation blocks at every fixed scaled lag. -/
def Transfer : Prop :=
  ∀ t : ℕ, Tendsto (fun p : ℕ × ℕ =>
    ‖forward (witness hS ha₁ ha p.2 p.1) p.2 t - witness hS ha₁ ha p.2 p.1‖)
    spatialLimit (𝓝 0)

lemma static_pair (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    Tendsto (fun p : ℕ × ℕ => (⟪probe q p.2 p.1,witness hS ha₁ ha p.2 p.1⟫_ℂ).re)
      spatialLimit (𝓝 (exchangeOverlap d a 1 0 1)) := by
  apply spatialLimit_of_tendsto (f:=fun M N => (⟪probe q N M,witness hS ha₁ ha N M⟫_ℂ).re)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  exact probe_witness_limit hS ha₁ ha hh ht hn (fun _ => M) (Eventually.of_forall (fun _ => hM))

lemma static_size :
    Tendsto (fun p : ℕ × ℕ => ‖witness hS ha₁ ha p.2 p.1‖^2)
      spatialLimit (𝓝 (exchangeSigma d a^2)) := by
  apply spatialLimit_of_tendsto (f:=fun M N => ‖witness hS ha₁ ha N M‖^2)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with M hM
  exact witness_norm_limit hS ha₁ ha (fun _ => M) (Eventually.of_forall (fun _ => hM))

theorem moving_pair (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hy : Transfer hS ha₁ ha) (t : ℕ) :
    Tendsto (fun p : ℕ × ℕ => (⟪forward (probe q p.2 p.1) p.2 t,witness hS ha₁ ha p.2 p.1⟫_ℂ).re)
      spatialLimit (𝓝 (exchangeOverlap d a 1 0 1)) := by
  let G (N M : ℕ) := forward (probe q N M) N t
  let Y (N M : ℕ) := witness hS ha₁ ha N M
  have he := (hy t).const_mul (Real.sqrt (bound q))
  rw [mul_zero] at he
  have h₀ : Tendsto (fun p : ℕ × ℕ =>
      (⟪G p.2 p.1,forward (Y p.2 p.1) p.2 t - Y p.2 p.1⟫_ℂ).re) spatialLimit (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun p => ?_) he
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    dsimp only [G]
    rw [forward,Bond.norm_U]
    exact Real.le_sqrt_of_sq_le (norm_probe hh ht hn _ _)
  have h := (static_pair hS ha₁ ha hh ht hn).sub h₀
  simpa only [G,Y,forward,inner_sub_right,Bond.inner_U,Complex.sub_re,sub_sub_cancel,sub_zero] using h

/-- The measured covariance of the two spatial pulses. -/
def observed (q : Matrix (Fin d) (Fin d) ℂ) (N t M : ℕ) :=
  (⟪forward (probe q N M) N t,probe q N M⟫_ℂ).re

lemma forward_pair (v : Hs d) (N i j : ℕ) :
    (⟪forward v N i,forward v N j⟫_ℂ).re = (⟪forward v N (Nat.dist i j),v⟫_ℂ).re := by
  have h (i j : ℕ) (h : j ≤ i) : ⟪forward v N i,forward v N j⟫_ℂ =
      ⟪forward v N (Nat.dist i j),v⟫_ℂ := by
    rw [forward,forward,forward,Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,
      show (N:ℝ)^3*i = (N:ℝ)^3*j + (N:ℝ)^3*(i-j) by ring,
      Bond.U_add,Bond.inner_U]
  rcases le_total j i with e|e
  · rw [h i j e]
  · rw [←inner_conj_symm,Complex.conj_re,h j i e,Nat.dist_comm]

lemma observed_average (q : Matrix (Fin d) (Fin d) ℂ) (N M T : ℕ) :
    lagAverage (observed q N) T M =
      ‖∑ i ∈ range T,forward (probe q N M) N i‖^2 / (T:ℝ)^2 := by
  simp only [lagAverage,@norm_sq_eq_re_inner ℂ,sum_inner,inner_sum,
    RCLike.re_to_complex,Complex.re_sum,forward_pair,observed]
  rw [sum_comm]

end Kpz.ModeExclusion.Microscopic
