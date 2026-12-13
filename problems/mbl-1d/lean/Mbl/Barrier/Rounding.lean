module

public import Mbl.Barrier.Intertwine
public import Mbl.Barrier.Commuting
public import Mbl.Barrier.Perturb

/-!
# A conserved sign with dimension independent error

A successful field test at energy width w is enough to round an
approximate conserved sign near the measured observable. Neither the
error estimate nor the bound on commutators with other observables
contains a factor for the number of levels.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Probability Mbl.Probability.Packet Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

def rounded (hH : H.IsHermitian) (T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  dressed U (mark U T)

omit [DecidableEq ι] in
lemma mark_sq (U T : Matrix ι ι ℂ) (i : ι) : mark U T i * mark U T i = 1 :=
  nearestSign_sq _

lemma rounded_hermitian (hH : H.IsHermitian) (T : Matrix ι ι ℂ) :
    (rounded hH T).IsHermitian := dressed_hermitian _ _

lemma rounded_sq (hH : H.IsHermitian) (T : Matrix ι ι ℂ) :
    rounded hH T * rounded hH T = 1 :=
  dressed_sq hH.eigenvectorUnitary.property (mark_sq _ _)

/-- The marked eigenvectors give a separated spectral function of H. -/
structure Conserved (H S : Matrix ι ι ℂ) (w : ℝ) : Prop where
  hermitian : S.IsHermitian
  square : S * S = 1
  transfer : ∀ A, ‖S*A-A*S‖ ≤ 33/w * ‖H*A-A*H‖

lemma Conserved.inherits {S A : Matrix ι ι ℂ} (h : Conserved H S w)
    (hc : Commute H A) : Commute S A := by
  have g := h.transfer A
  rw [hc.eq, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at g
  exact g

lemma Conserved.commutes {S : Matrix ι ι ℂ} (h : Conserved H S w) :
    Commute S H := h.inherits (Commute.refl _)

theorem rounded_conserved (hH : H.IsHermitian) (hw : 0 < w)
    (hv : ¬ QuasiVisible H T w (1/4)) (hq : Q * Q = 1) (hc : ‖Q-T‖ ≤ 1/4)
    (hs : ‖H*Q-Q*H‖ ≤ w/4) : Conserved H (rounded hH T) w := by
  have hm : ‖H*Q-Q*H‖ / w ≤ 1/4 := (div_le_iff₀ hw).mpr (by linarith)
  have hu := hH.eigenvectorUnitary.property
  exact ⟨rounded_hermitian _ _, rounded_sq _ _,
    clipped_transfer hu hu (coords_spectral hH) (coords_spectral hH)
      (mark_sq _ T) (mark_sq _ T) hw
      (fun _ _ hd => separated hu (coords_spectral hH) hw hv hq hc hm hd.le)⟩

theorem rounded_error (hH : H.IsHermitian) (hw : 0 < w)
    (hv : ¬ QuasiVisible H T w (1/4)) (hQ : Q.IsHermitian)
    (hq : Q * Q = 1) (hc : ‖Q-T‖ ≤ 1/4) (hs : ‖H*Q-Q*H‖ ≤ w/4) :
    ‖rounded hH T - Q‖ ≤ 33/w * ‖H*Q-Q*H‖ := by
  let K := preserving H Q
  have hK : K.IsHermitian := preserving_hermitian hH hQ
  have hk : Commute K Q := preserving_commute H hq
  have hcost : ‖H-K‖ = ‖H*Q-Q*H‖/2 := preserving_cost H hq hQ
  have hd : ‖H-K‖ ≤ w/2 := by linarith
  have hU := hH.eigenvectorUnitary.property
  have hV := hK.eigenvectorUnitary.property
  have hE := coords_spectral hH
  have hF := coords_spectral hK
  have hfix : Q = rounded hK T := by
    have hb := basis_distance hV hF (half_pos hw) (inherited_test hv hd) hQ hq hc
    rw [hk.eq, sub_self, norm_zero, zero_div, mul_zero, norm_le_zero_iff, sub_eq_zero] at hb
    exact hb
  have hm : ‖H*Q-Q*H‖ / w ≤ 1/4 := (div_le_iff₀ hw).mpr (by linarith)
  have h := clipped_transfer hU hV hE hF (mark_sq _ T) (mark_sq _ T)
    (half_pos hw) (marked_agree hU hV hE hF hw hv hq hc hm hd hk) 1
  rw [mul_one, one_mul, mul_one, one_mul] at h
  conv_lhs => rhs; rw [hfix]
  rw [hcost] at h
  exact h.trans_eq (by ring)

/-- No constants in these two bounds depend on the number of levels.
The successful test is a property of the original pencil only. -/
theorem round_sign (hH : H.IsHermitian) (hw : 0 < w)
    (hv : ¬ QuasiVisible H T w (1/4)) (hQ : Q.IsHermitian) (hq : Q * Q = 1)
    (hc : ‖Q-T‖ ≤ 1/4) (hs : ‖H*Q-Q*H‖ ≤ w/4) :
    ∃ S, Conserved H S w ∧ ‖S-Q‖ ≤ 33/w * ‖H*Q-Q*H‖ :=
  ⟨rounded hH T, rounded_conserved hH hw hv hq hc hs, rounded_error hH hw hv hQ hq hc hs⟩

end Mbl.Barrier
