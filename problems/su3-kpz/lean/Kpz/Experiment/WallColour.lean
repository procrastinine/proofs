import Kpz.Experiment.SmallTransfer
import Kpz.Experiment.Wall

/-!
# The wall transfer in a colour basis

Second step of the proof of thm:wall.  After the global rotation that makes `q`
real diagonal with eigenvalues `y`, the density of the product state `ω_μ` on `Λ_N = [-N+1, N]` is
diagonal in the colour basis with entries `L(σ) = Π_x (1 + μ s_x y(σ_x))` (`wallL`,
`conj_wallDensity`), and

`ω_μ(Q_L - τ^N_t(Q_L)) = Σ_{σ,ρ} d^{-2N} |⟨ρ|V|σ⟩|² L(σ) (Q_L(σ) - Q_L(ρ))`, `V = e^{-itH_Λ}`

(`wallTraceTransfer_colour`).  Since `V` commutes with `Σ_x X_x` for every one-site operator `X`,
`⟨ρ|V|σ⟩ = 0` unless `Σ_x f(σ_x) = Σ_x f(ρ_x)` for every function `f` of the colour
(`spin_colour_conserved`): the colour counts are conserved.
-/
noncomputable section
open Matrix Finset
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows
open Kpz.Lax Kpz.Mixture

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The tilted mean of the transfer of a diagonal charge, as a trace. -/
lemma trace_diagonal_transfer {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (f Q : ι → ℝ) :
    (trace (diagonal (fun x => (f x : ℂ)) * (diagonal (fun x => (Q x : ℂ)) -
      Vᴴ * diagonal (fun x => (Q x : ℂ)) * V))).re / Fintype.card ι =
      ∑ x, ∑ y, twoWeight V x y * (f x * (Q x - Q y)) := by
  have hterm : ∀ x, ((diagonal (fun x => (Q x : ℂ)) -
      Vᴴ * diagonal (fun x => (Q x : ℂ)) * V) x x).re =
      Q x - ∑ y, Complex.normSq (V y x) * Q y := by
    intro x
    rw [Matrix.sub_apply, diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re, Matrix.mul_apply,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_diagonal, conjTranspose_apply, mul_right_comm, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcol : ∀ x, ∑ y, twoWeight V x y = (Fintype.card ι : ℝ)⁻¹ := twoWeight_col hV
  rw [Matrix.trace, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul, hterm]
  have e : ∑ y, twoWeight V x y * (f x * (Q x - Q y)) =
      f x * (Q x * ∑ y, twoWeight V x y - ∑ y, twoWeight V x y * Q y) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, hcol]
  have e2 : ∑ y, twoWeight V x y * Q y =
      (∑ y, Complex.normSq (V y x) * Q y) / Fintype.card ι := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by unfold twoWeight; ring
  rw [e2]
  ring

/-- If `V` commutes with a diagonal matrix `F`, a transition `x → y` of positive probability
preserves the value of `F`. -/
lemma twoWeight_conserved {V : Matrix ι ι ℂ} {F : ι → ℂ}
    (h : diagonal F * V = V * diagonal F) {x y : ι} (hw : twoWeight V x y ≠ 0) : F x = F y := by
  have hV : V y x ≠ 0 := by
    intro h0
    apply hw
    unfold twoWeight
    rw [h0, map_zero, zero_div]
  have h1 := congrFun (congrFun h y) x
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h1
  exact (mul_left_cancel₀ hV h1).symm

end general

variable {d : ℕ} [NeZero d]

/-- **Conservation of the colour counts** (proof of thm:wall): `⟨ρ| e^{-isH_Λ} |σ⟩ = 0` unless
`Σ_x f(σ_x) = Σ_x f(ρ_x)` for every function `f` of the colour. -/
theorem spin_colour_conserved (L : ℕ) (s : ℝ) (f : Fin d → ℝ) {σ ρ : Cfg d L}
    (hw : twoWeight (spinUnitary d L s) σ ρ ≠ 0) : ∑ i, f (σ i) = ∑ i, f (ρ i) := by
  have h := commute_total (suInvariant_spinUnitary (d := d) L s) (diagonal fun c => (f c : ℂ))
  rw [totalOp_diagonal] at h
  have h2 := twoWeight_conserved h hw
  exact_mod_cast h2

/-- A tensor product of diagonal matrices is diagonal. -/
lemma tpv_diagonal {m : ℕ} (f : Fin m → Fin d → ℂ) :
    tpv (fun i => diagonal (f i)) = diagonal fun σ : Cfg d m => ∏ i, f i (σ i) := by
  ext σ σ'
  rw [diagonal_apply]
  unfold tpv
  by_cases h : σ = σ'
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

/-- The density `L(σ) = Π_i (1 + μ s_i y(σ_i))` of the wall state in the colour basis
(proof of thm:wall). -/
def wallL {L : ℕ} (y : Fin d → ℝ) (μ : ℝ) (s : Fin L → ℝ) (σ : Cfg d L) : ℝ :=
  ∏ i, (1 + μ * s i * y (σ i))

/-- The signs `s_x` of the wall on `Λ_N = [-N+1, N]`: `+1` on the left half, `-1` on the right. -/
def halfSign (N : ℕ) : Fin (2 * N) → ℝ := fun i => if (i : ℕ) < N then 1 else -1

lemma halfSign_eq (N : ℕ) (i : Fin (2 * N)) : halfSign N i = wallSign (1 - (N : ℤ) + i) := by
  unfold halfSign wallSign
  by_cases h : (i : ℕ) < N
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- The wall density is diagonal in the colour basis of a real diagonal `g q g^*`. -/
lemma conj_wallDensity {q G : Matrix (Fin d) (Fin d) ℂ} (hG : G * Gᴴ = 1) {y : Fin d → ℝ}
    (hy : G * q * Gᴴ = diagonal fun c => (y c : ℂ)) (μ : ℝ) (N : ℕ) :
    tp G * wallDensity q μ (1 - (N : ℤ)) (2 * N) * tp Gᴴ =
      diagonal fun σ : Cfg d (2 * N) => ((wallL y μ (halfSign N) σ : ℝ) : ℂ) := by
  unfold wallDensity tp
  rw [tpv_mul, tpv_mul]
  have hsite : ∀ i : Fin (2 * N), G * wallSite q μ (1 - (N : ℤ) + i) * Gᴴ =
      diagonal fun c => (((1 + μ * halfSign N i * y c : ℝ)) : ℂ) := by
    intro i
    unfold wallSite
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hG, Matrix.mul_smul, Matrix.smul_mul, hy,
      ← halfSign_eq]
    ext a b
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, diagonal_apply, diagonal_apply]
    by_cases h : a = b
    · rw [if_pos h, if_pos h, if_pos h]; push_cast; simp
    · rw [if_neg h, if_neg h, if_neg h]; simp
  simp_rw [hsite]
  rw [tpv_diagonal]
  congr 1
  funext σ
  unfold wallL
  push_cast
  rfl

/-- **The wall transfer as a tilted two-measurement mean** (proof of thm:wall):
`ω_μ(Q_L - τ^N_t(Q_L)) = E_0[L(σ) (Q_L(σ) - Q_L(ρ))]`. -/
theorem wallTraceTransfer_colour {q G : Matrix (Fin d) (Fin d) ℂ} (hG : G * Gᴴ = 1)
    {y : Fin d → ℝ} (hy : G * q * Gᴴ = diagonal fun c => (y c : ℂ)) (N : ℕ) (t μ : ℝ) :
    wallTraceTransfer q N t μ = ∑ σ, ∑ ρ, twoWeight (spinUnitary d (2 * N) (-t)) σ ρ *
      (wallL y μ (halfSign N) σ * (colSum y (leftW N) σ - colSum y (leftW N) ρ)) := by
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  set T : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ := tp G with hT
  set T' : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ := tp Gᴴ with hT'
  have h1 : T' * T = 1 := by rw [hT, hT', tp_mul, hG', tp_one]
  have hV : (spinUnitary d (2 * N) (-t))ᴴ * spinUnitary d (2 * N) (-t) = 1 :=
    Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary (d := d) (L := 2 * N) (-t))
  have hins : ∀ A B : Matrix (Cfg d (2 * N)) (Cfg d (2 * N)) ℂ,
      T * (A * B) * T' = (T * A * T') * (T * B * T') := by
    intro A B
    calc T * (A * B) * T' = T * A * (1 : Matrix _ _ ℂ) * B * T' := by
          rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (T * A * T') * (T * B * T') := by rw [← h1]; simp only [Matrix.mul_assoc]
  have hQ : T * leftCharge q N * T' =
      diagonal fun σ => ((colSum y (leftW N) σ : ℝ) : ℂ) := by
    rw [hT, hT', leftCharge_eq_wCharge, conj_tp_wCharge hG, hy, wCharge_diagonal]
  have hX : T * (leftCharge q N - heisenberg t (leftCharge q N)) * T' =
      diagonal (fun σ => ((colSum y (leftW N) σ : ℝ) : ℂ)) -
        (spinUnitary d (2 * N) (-t))ᴴ * diagonal (fun σ => ((colSum y (leftW N) σ : ℝ) : ℂ)) *
          spinUnitary d (2 * N) (-t) := by
    have hh : T * heisenberg t (leftCharge q N) * T' =
        (spinUnitary d (2 * N) (-t))ᴴ * diagonal (fun σ => ((colSum y (leftW N) σ : ℝ) : ℂ)) *
          spinUnitary d (2 * N) (-t) := by
      unfold heisenberg
      rw [hins, hins, hQ, hT, hT', conj_tp_spinUnitary hG, conj_tp_spinUnitary hG,
        spinUnitary_adjoint, neg_neg]
    rw [Matrix.mul_sub, Matrix.sub_mul, hQ, hh]
  have htr : trace (wallDensity q μ (1 - (N : ℤ)) (2 * N) *
      (leftCharge q N - heisenberg t (leftCharge q N))) =
      trace (diagonal (fun σ : Cfg d (2 * N) => ((wallL y μ (halfSign N) σ : ℝ) : ℂ)) *
        (diagonal (fun σ => ((colSum y (leftW N) σ : ℝ) : ℂ)) -
          (spinUnitary d (2 * N) (-t))ᴴ * diagonal (fun σ => ((colSum y (leftW N) σ : ℝ) : ℂ)) *
            spinUnitary d (2 * N) (-t))) := by
    rw [← conj_wallDensity hG hy, ← hX, ← hins, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
  rw [← trace_diagonal_transfer hV, card_Cfg, wallTraceTransfer, htr]
  rw [show ((d : ℂ) ^ (2 * N))⁻¹ = (((d : ℝ) ^ (2 * N))⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  ring

end Kpz.Experiment
