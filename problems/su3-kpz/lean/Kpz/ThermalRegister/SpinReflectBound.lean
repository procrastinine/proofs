import Kpz.ThermalRegister.SpinControl

/-!
# Error and size bounds for the rotated gradient

Derivative estimates for the spectral projections are applied to each
register current. Since the currents stay in their original sector,
their total squared mixed gradient is exactly the Casimir times the
input squared mixed gradient.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {I : Type} [Fintype I] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)

lemma current_energy (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    ∑ b, hn (adM (Xof A) (current A Y b))^2 =
      e i * hn (adM (Xof A) (auxHom α _ Y))^2 := by
  have he (b : Fin N) :
      A.cas (adM (A.T b) Y) = (e i:ℂ) • adM (A.T b) Y := by
    simpa only [Sec.P_adM,hy] using hc i (adM (A.T b) Y)
  have he' : A.cas Y = (e i:ℂ) • Y := by simpa only [hy] using hc i Y
  simp only [current,pair_gradient A _ (he _),pair_gradient A _ he',← Finset.mul_sum,
    sum_inner A Y he']
  ring

/-- Only the derivatives on register inputs need to be controlled.
An actual separation of split-Casimir eigenvalues is sufficient.
The centered-frame estimate also works when some values coincide. -/
structure GradientBound (P : PairSpectrum A S.V I) (s : ℝ) : Prop where
  projections : ∀ Y : Matrix α α ℂ,
    s^2 * (∑ j, hn (adM (P.P j) (auxHom α _ Y))^2) ≤
      2*hn (adM (Xof A) (auxHom α _ Y))^2
  functions : ∀ {z : I → ℂ}, (∀ i, ‖z i‖ ≤ 1) → ∀ Y : Matrix α α ℂ,
    s^2 * hn (adM (P.op z) (auxHom α _ Y))^2 ≤
      4*hn (adM (Xof A) (auxHom α _ Y))^2

theorem separated_gradient {s : ℝ} (hs : 0 ≤ s)
    (hg : ∀ ⦃i j⦄, i ≠ j → s ≤ |P.x i-P.x j|) : GradientBound P s :=
  ⟨fun Y => projection_gap P hs hg (auxHom α _ Y),
    fun {z} hz Y => op_gap P hs hg (z:=z) hz (auxHom α _ Y)⟩

variable {s : ℝ} (hg : GradientBound P s)

include hg

include h in
/-- The commutators with the gate in the rotated gradient. -/
theorem rotation_tail (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) (u : ℝ) :
    s^2 * hn (rotationTail A (P.op (z u)) Y)^2 ≤
      4*(N*S.V.cT)*e i*hn (adM (Xof A) (auxHom α _ Y))^2 := by
  have h₁ := right_cauchy (right_herm S) (site_square S)
    (fun b => adM (current A Y b) (P.op (z u)))
  have h₂ := sum_le_sum (s:=univ) fun b _ =>
    hg.functions (z:=z u) (fun i => (label_norm h u i).le) (adM (A.T b) Y)
  rw [← Finset.mul_sum,← Finset.mul_sum] at h₂
  change s^2 * (∑ b, hn (adM (P.op (z u)) (current A Y b))^2) ≤
      4 * ∑ b, hn (adM (Xof A) (current A Y b))^2 at h₂
  rw [current_energy hc i Y hy] at h₂
  have h₃ (b : Fin N) : hn (adM (current A Y b) (P.op (z u))) =
      hn (adM (P.op (z u)) (current A Y b)) := by rw [ad_skew,hn_neg]
  simp_rw [h₃] at h₁
  have := S.cV_pos
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ N*S.V.cT)).trans_eq (by ring)

/-- The total weight of the blocks which are not joined by an edge. -/
theorem loose_blocks (hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) (Y : Matrix α α ℂ) (hy : Sec.P i Y = Y) :
    s^2 * (∑ k, ∑ j, hn ((∑ b, adM (P.P k) (current A Y b) * siteR S.V b) * P.P j)^2) ≤
      2*(N*S.V.cT)*e i*hn (adM (Xof A) (auxHom α _ Y))^2 := by
  simp_rw [sum_right]
  have h₁ := sum_le_sum (s:=univ) fun k _ => right_cauchy (right_herm S) (site_square S)
    (fun b => adM (P.P k) (current A Y b))
  rw [← Finset.mul_sum,sum_comm] at h₁
  have h₂ := sum_le_sum (s:=univ) fun b _ => hg.projections (adM (A.T b) Y)
  rw [← Finset.mul_sum,← Finset.mul_sum] at h₂
  change s^2 * (∑ b, ∑ j, hn (adM (P.P j) (current A Y b))^2) ≤
      2 * ∑ b, hn (adM (Xof A) (current A Y b))^2 at h₂
  rw [current_energy hc i Y hy] at h₂
  have := S.cV_pos
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ N*S.V.cT)).trans_eq (by ring)

theorem spectral_change (u : ℝ) (Y : Matrix α α ℂ) :
    s^2 * (∑ b, hn (change (spectralGate h u) S.V Y b)^2) ≤
      16*(N*S.V.cT)*hn (adM (Xof A) (auxHom α _ Y))^2 := by
  have he (Z : PairM α (Fin d)) : hn (adM (spectralGate h u).R Z) =
      hn (adM (P.op (z u)) Z) := by
    change hn (adM (Complex.I • P.op (z u)) Z) = _
    rw [ad_apply,ad_apply,smul_mul_assoc,mul_smul_comm,← smul_sub,hn_smul,Complex.norm_I,
      one_mul]
  have hb := change_bound (spectralGate h u) S Y
  rw [he] at hb
  have hd := hg.functions (z:=z u) (fun i => (label_norm h u i).le) Y
  have := S.cV_pos
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  ring

end Casimir

end Kpz.ThermalRegister
