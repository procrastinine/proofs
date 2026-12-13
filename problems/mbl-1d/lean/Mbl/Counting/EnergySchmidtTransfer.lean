module

public import Mbl.Counting.EnergySchmidt
public import Mbl.Counting.QuasimodeForward

/-!
# A Schmidt test for energy transfer in a closed chain

An orthonormal family of approximate eigenstates with a large squared
Schmidt coefficient forces positive probability of bounded left energy
transfer. The family may occupy only part of a basis and its energies
may coincide. Only the norm of the deleted interaction appears in the
energy resolution.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {L R I J : Type*} [Fintype L] [Fintype R] [Fintype I] [Fintype J]
    [DecidableEq L] [DecidableEq R]
    {P : I → Matrix L L ℂ} {Q : J → Matrix R R ℂ}
    [Nonempty L] [Nonempty R] [Nonempty J]
    {H U : Matrix (L × R) (L × R) ℂ} {E : L × R → ℝ} {T r b η a : ℝ}

/-- A bound using each column's own residual and Schmidt coefficient,
before averaging over the basis. -/
theorem columns (hH : H.IsHermitian) (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (hb : ‖H - separated P Q m n‖ ≤ b)
    (hU : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (hT : 0 < T) (hr : 0 < r) (E : L × R → ℝ) :
    (∑ k, let d := size (H *ᵥ U.col k - (E k : ℂ) • U.col k)
          max ((max (‖column U k‖ - (b+d)/r) 0)^2 - d*T/4) 0 ^2) /
      (Fintype.card (L × R) : ℝ) ≤
      2 * triangular (fun t => inRange (fun i => P i ⊗ₖ (1 : Matrix R R ℂ))
        m H t (2*r)) T := by
  have ht := quasimode_columns hH (projective_left (R := R) hp) m hU hT
    (show 0 ≤ 2*r by positivity) E
  rw [ite_eq_right (show (2:ℝ)*r ≠ 0 by positivity)] at ht
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)) ht
  obtain ⟨z,hz⟩ := interval hp hq m n hb (size_unit (col_unit hU k))
    (le_refl (size (H *ᵥ U.col k - (E k : ℂ) • U.col k))) hr
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max
    (sub_le_sub (hz.trans (intervalProb_le_peak (projective_left hp) hU m k _ z)) le_rfl)
    le_rfl) _

/-- A dimension-free bound for a selected set S of columns. No
assumptions on the columns outside S are needed beyond orthonormality
of the full basis. -/
theorem fraction (hH : H.IsHermitian) (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (hb : ‖H - separated P Q m n‖ ≤ b)
    (hU : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (hT : 0 < T) (ha : 0 < a) (hη : η ≤ 1)
    (S : Finset (L × R))
    (he : ∀ k ∈ S, size (H *ᵥ U.col k - (E k : ℂ) • U.col k) ≤ η)
    (hs : ∀ k ∈ S, a ≤ ‖column U k‖^2) :
    (S.card : ℝ) / (Fintype.card (L × R) : ℝ) * max (a/4 - η*T/4) 0 ^2 ≤
      2 * triangular (fun t => inRange (fun i => P i ⊗ₖ (1 : Matrix R R ℂ))
        m H t (4*(1+b)/√a)) T := by
  have hb₀ := (norm_nonneg _).trans hb
  have hr : 0 < 4*(1+b)/√a := by positivity
  have ht := quasimode_fraction hH (projective_left (R := R) hp) m hU hT hr.le S he
    (fun k hk => quasimode hp hq m n hb (size_unit (col_unit hU k))
      ((he k hk).trans hη) ha (hs k hk))
  rwa [ite_eq_right hr.ne'] at ht

/-- When the product of time and residual is at most half the Schmidt
threshold, the probability is at least the selected fraction times
a²/128, uniformly in the two subsystem dimensions. -/
theorem lower (hH : H.IsHermitian) (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (hb : ‖H - separated P Q m n‖ ≤ b)
    (hU : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (hT : 0 < T) (ha : 0 < a) (hη : η ≤ 1) (hw : η*T ≤ a/2)
    (S : Finset (L × R))
    (he : ∀ k ∈ S, size (H *ᵥ U.col k - (E k : ℂ) • U.col k) ≤ η)
    (hs : ∀ k ∈ S, a ≤ ‖column U k‖^2) :
    (S.card : ℝ) / (Fintype.card (L × R) : ℝ) * a^2 / 128 ≤
      triangular (fun t => inRange (fun i => P i ⊗ₖ (1 : Matrix R R ℂ))
        m H t (4*(1+b)/√a)) T := by
  have ht := fraction hH hp hq m n hb hU hT ha hη S he hs
  have hq₀ := pow_le_pow_left₀ (show 0 ≤ a/8 by positivity)
    (show a/8 ≤ max (a/4-η*T/4) 0 from le_max_of_le_left (by linarith)) 2
  have hl := (mul_le_mul_of_nonneg_left hq₀
    (show 0 ≤ (S.card : ℝ) / (Fintype.card (L × R) : ℝ) by positivity)).trans ht
  linarith

end Mbl.Counting.EnergySchmidt
