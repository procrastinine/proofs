module

public import Squeezing.ChainProjection
public import Squeezing.Protection
public import Squeezing.Robust

@[expose] public section


/-! # Autonomous path evolution compared with explicit twisting amplitudes

The exchange is the open path sum of identity minus adjacent SWAP.
The anisotropy ε multiplies the nearest-neighbour sum of spin-z products.
The comparison state is defined directly in the computational basis. -/

noncomputable section
namespace Squeezing.ProtectedChain
open ChainOperators ChainProjection Exchange
open scoped BigOperators InnerProductSpace

def particles (n : ℕ) : ℝ := ((n+2 : ℕ) : ℝ)

def eigenvalue (n : ℕ) (x : Config (n+2)) : ℂ :=
  ((∑ i, z x i)^2 - ((n+2:ℕ):ℂ)/4) / (n+2:ℕ)

def ideal (n : ℕ) (ε t : ℝ) : Space (n+2) := WithLp.toLp 2 fun x =>
  Complex.exp ((t:ℂ)*(-Complex.I*((ε:ℂ)*eigenvalue n x))) * plusX (n+2) x

def actual (n : ℕ) (ε t : ℝ) : Space (n+2) :=
  Protection.schrodinger (chainH n ε) t (plusX (n+2))

theorem ideal_evolution (n : ℕ) (ε t : ℝ) :
    Protection.schrodinger
       (projector (n+2) * ((ε:ℂ) • zz n) * projector (n+2)) t (plusX (n+2)) =
      ideal n ε t := by
  let V := (ε:ℂ) • zz n
  let P := projector (n+2)
  let D := diagonal (fun x => (ε:ℂ)*eigenvalue n x)
  have hp : P (plusX (n+2)) = plusX (n+2) := projector_fixes _ (plusX_symmetric _)
  have hc (y : Space (n+2)) : P (V (P y)) = D (P y) := by
    change P ((ε:ℂ) • zz n (P y)) = _
    rw [map_smul]
    apply PiLp.ext
    intro x
    change (ε:ℂ)* (projector (n+2) (zz n (projector (n+2) y)) x) =
      ((ε:ℂ)*eigenvalue n x) * P y x
    rw [compressed_anisotropy]
    dsimp [eigenvalue,P]
    ring
  rw [Protection.compressed_flow_eq V P D _ t projector_idempotent hp hc]
  apply PiLp.ext
  intro x
  exact Protection.diagonal_coordinate D (EuclideanSpace.proj x)
    ((ε:ℂ)*eigenvalue n x) (fun y => rfl) (plusX (n+2)) t

/-- Concrete Hamiltonian norm estimate for every length, time, and nonnegative
anisotropy, with the comparison ket written as exact complex amplitudes. -/
theorem trajectory_bound (n : ℕ) (ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    ‖actual n ε t - ideal n ε t‖ ≤ (1+(ε*particles n)*t) *
      Real.sqrt (2*(ε*particles n)/(1/(2*(particles n)^4))) := by
  let N := particles n
  have hN : 0 < N := by dsimp [N, particles]; positivity
  have hnorm : ‖(ε:ℂ) • zz n‖ ≤ ε*N := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    apply mul_le_mul_of_nonneg_left _ hε
    exact (zz_norm n).trans (by dsimp [N,particles]; push_cast; linarith)
  have hvs (u v : Space (n+2)) :
      inner ℂ (((ε:ℂ) • zz n) u) v = inner ℂ u (((ε:ℂ) • zz n) v) := by
    simp only [smul_apply]
    rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), zz_symmetric]
    simp
  rw [← ideal_evolution]
  apply Protection.hamiltonian_protection (exchangeH _) ((ε:ℂ) • zz n) (projector _)
    (plusX _) t (1/(2*N^4)) (ε*N) ht (by positivity) hnorm
    exchange_symmetric hvs projector_hermitian projector_idempotent
    (fun y => exchange_kills_symmetric _ (projector_range y))
    (chain_gap (by omega)) (projector_fixes _ (plusX_symmetric _)) (plusX_norm _)

def anisotropy (n : ℕ) : ℝ := 1/(particles n)^16

def duration (n : ℕ) (μ : ℝ) : ℝ := particles n * μ * (particles n)^16

/-- The uniform model hypotheses have been discharged. The only inputs to
the small-error estimate are N=n+2, μ≥0 and the finite witness window. -/
theorem tuned_trajectory (n : ℕ) (μ : ℝ) (hμ : 0 ≤ μ) :
    ‖actual n (anisotropy n) (duration n μ) - ideal n (anisotropy n) (duration n μ)‖ ≤
      (1+particles n*(particles n*μ))*Real.sqrt
        (2*(particles n / (particles n)^16)/(1/(2*(particles n)^4))) := by
  have hN : 0 < particles n := by dsimp [particles]; positivity
  have h := trajectory_bound n (anisotropy n) (duration n μ)
    (by unfold anisotropy; positivity) (by unfold duration; positivity)
  convert h using 1
  unfold anisotropy duration
  congr 1
  · field_simp
  · congr 1
    ring

theorem tuned_closeness (n : ℕ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hwin : particles n * μ ≤ 2*particles n) :
    ‖actual n (anisotropy n) (duration n μ) - ideal n (anisotropy n) (duration n μ)‖
      ≤ 6/(particles n)^3 :=
  (tuned_trajectory n μ hμ).trans
    (Robust.path_error _ _ (by dsimp [particles]; push_cast; linarith) hwin)

/-- At the tuned time the exact reference phase is the OAT phase times a
single global factor exp(iμN/4), independent of the configuration. -/
theorem ideal_amplitude (n : ℕ) (μ : ℝ) (x : Config (n+2)) :
    ideal n (anisotropy n) (duration n μ) x =
      Complex.exp ((μ:ℂ)*Complex.I*(n+2:ℕ)/4) *
        Complex.exp (-((μ:ℂ)*(∑ i, z x i)^2)*Complex.I) * plusX (n+2) x := by
  change Complex.exp _ * _ = _
  rw [← Complex.exp_add]
  congr 2
  dsimp [anisotropy,duration,eigenvalue,particles]
  push_cast
  have hN : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  field_simp [hN]
  ring

theorem actual_norm (n : ℕ) (ε t : ℝ) : ‖actual n ε t‖ = 1 :=
  (Protection.schrodinger_norm _ (chain_symmetric n ε) t _).trans (plusX_norm _)

theorem ideal_norm (n : ℕ) (ε t : ℝ) : ‖ideal n ε t‖ = 1 := by
  let P := projector (n+2)
  let V := (ε:ℂ) • zz n
  have hV (u v : Space (n+2)) : inner ℂ (V u) v = inner ℂ u (V v) := by
    unfold V
    simp only [smul_apply]
    rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), zz_symmetric]
    simp
  have hPVP (u v : Space (n+2)) :
      inner ℂ ((P*V*P) u) v = inner ℂ u ((P*V*P) v) := by
    change inner ℂ (P (V (P u))) v = inner ℂ u (P (V (P v)))
    rw [projector_hermitian, hV, projector_hermitian]
  rw [← ideal_evolution]
  exact (Protection.schrodinger_norm _ hPVP t _).trans (plusX_norm _)

end Squeezing.ProtectedChain
