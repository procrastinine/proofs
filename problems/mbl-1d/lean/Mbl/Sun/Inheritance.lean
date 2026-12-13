module

public import Mbl.Sun.Cesaro
public import Mbl.Sun.Limit

/-!
# Lower bounds survive the thermodynamic limit

A common lower bound on the finite-volume plateaus passes to the
time average of the limiting autocorrelation. No uniformity in the
finite-volume convergence time is assumed.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Average

open Matrix Filter Mbl.Memory
open scoped Matrix.Norms.L2Operator Topology

namespace Test

theorem fourier (w : Test) (u : ℝ) :
    ∃ a b : ℝ, (∀ s, w.signal (fun t => Real.cos (t*u)) s =
          a * Real.cos (s*u) + b * Real.sin (s*u)) ∧
          w.energy (fun t => Real.cos (t*u)) = a^2 + b^2 := by
  induction w with
  | nil => exact ⟨0,0,by simp [signal],by simp [energy]⟩
  | add w x t ih =>
    obtain ⟨a,b,hs,hq⟩ := ih
    refine ⟨a+x*Real.cos (t*u), b+x*Real.sin (t*u), ?_, ?_⟩
    · intro s
      rw [signal, hs, sub_mul, Real.cos_sub]
      ring
    · rw [energy, hq, hs, zero_mul, Real.cos_zero]
      linear_combination -x^2 * Real.sin_sq_add_cos_sq (t*u)

theorem constant (w : Test) :
    (∀ u, w.signal (fun _ => 1) u = w.mass) ∧ w.energy (fun _ => 1) = w.mass^2 := by
  induction w with
  | nil => simp [signal, mass, energy]
  | add w a t ih =>
    simp only [mass, signal, energy, ih.1, ih.2, mul_one]
    exact ⟨fun _ => trivial, by ring⟩

lemma linear (w : Test) (C : ℝ → ℝ) (k : ℝ) :
    (∀ u, w.signal (fun t => C t * k) u = w.signal C u * k) ∧
    w.energy (fun t => C t * k) = w.energy C * k := by
  induction w with
  | nil => simp [signal, energy]
  | add w a t ih =>
    simp only [signal, energy, ih.1, ih.2]
    exact ⟨fun _ => by ring, by ring⟩

lemma sum (w : Test) {κ : Type*} [Fintype κ] (F : κ → ℝ → ℝ) :
    (∀ u, w.signal (fun t => ∑ i, F i t) u = ∑ i, w.signal (F i) u) ∧
    w.energy (fun t => ∑ i, F i t) = ∑ i, w.energy (F i) := by
  induction w with
  | nil => simp [signal, energy]
  | add w a t ih =>
    simp only [signal, energy, ih.1, ih.2, Finset.mul_sum, Finset.sum_add_distrib]
    exact ⟨fun _ => trivial, trivial⟩

end Test

theorem lower_plateau {ι : Type*} [Fintype ι] [DecidableEq ι] {H Z : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hZ : Z.IsHermitian) : Lower (corr H Z) (plateau hH Z) := by
  intro w
  let E := hH.eigenvalues
  let X := coords (hH.eigenvectorUnitary : Matrix ι ι ℂ) Z
  let F (i j : ι) (t : ℝ) := Real.cos (t * (E i - E j)) * Complex.normSq (X i j)
  have he : corr H Z = fun t =>
      (∑ i, ∑ j, F i j t) * (Fintype.card ι : ℝ)⁻¹ := by
    funext t
    rw [← div_eq_mul_inv]
    exact corr_eq_cos_sum hH.eigenvectorUnitary.property (coords_spectral hH) hZ t
  rw [he, (w.linear _ _).2, (w.sum (fun i t => ∑ j, F i j t)).2]
  change ((∑ i, ∑ j, if E i = E j then Complex.normSq (X i j) else 0) /
    (Fintype.card ι : ℝ)) * w.mass^2 ≤ _
  rw [div_mul_eq_mul_div, div_eq_mul_inv, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [(w.sum (F i)).2, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold F
  rw [(w.linear _ _).2]
  by_cases h : E i = E j
  · rw [ite_eq_left h, h]
    simp only [sub_self, mul_zero, Real.cos_zero, w.constant.2, mul_comm]
    exact le_rfl
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨a,b,_,hf⟩ := w.fourier (E i-E j)
    rw [hf]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

end Mbl.Sun.Average

namespace Mbl.Sun.Sequence.Chain

open Matrix Filter Mbl.Memory
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)

/-- The exact long-time plateau of the tracked spin at a finite size. -/
def memory (n : ℕ) (ω : ℕ → ℝ) :=
  plateau ((C.run n).herm (take n ω)) (C.run n).Z

variable {ω : ℕ → ℝ}

theorem amplitude_bound (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) : |C.amplitude n ω t| ≤ 1 := by
  have h := deficit_mem ((C.run n).herm (take n ω)) (C.run n).sign (C.run n).square t
  change 1 - C.amplitude n ω t ∈ Set.Icc (0 : ℝ) 2 at h
  exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

/-- A positive common lower bound on the plateaus survives taking the
thermodynamic limit before time averaging. -/
theorem inherit_memory (hs : Summable fun n => C.increment n ω) {d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ᶠ n in atTop, d ≤ C.memory n ω) :
    d ≤ Average.weight (C.limit ω) ∧
      Tendsto (Average.mean (C.limit ω)) atTop (𝓝 (Average.weight (C.limit ω))) := by
  apply Average.time_average (C.limit_continuous hs) _ _ hd
  · intro t
    exact le_of_tendsto (C.amplitude_tendsto hs t).abs
      (Eventually.of_forall fun n => C.amplitude_bound n ω t)
  · refine Average.Lower.of_tendsto (C.amplitude_tendsto hs) ?_
    filter_upwards [hm] with n hn
    intro w
    exact (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans
      (Average.lower_plateau ((C.run n).herm (take n ω)) (C.run n).sign w)

end Mbl.Sun.Sequence.Chain
