module

public import Squeezing.SpectrumBracket

@[expose] public section

/-!
# Uniform bounds for spatial averages
-/

noncomputable section
namespace Squeezing.Ward
open Filter
open scoped Topology

open TowerIdentity ChainOperators

variable {N k l : ℕ} {A B H : Op N} {J K T U C R : ℝ}

/-- A sum normalized by a volume V, which need not be the total number
of qubits. The per-site term budget is C/V. -/
def Average (A : Op N) (k : ℕ) (C V : ℝ) := Expansion A k (C/V) C

variable {V : ℝ}

namespace Average

theorem positive (a : Average A k C V) : 0 ≤ C := Expansion.bound a

theorem larger (a : Average A k C V) (hk : k ≤ l) (h : C ≤ T) (hv : 0 < V) :
    Average A l T V := Expansion.grow a hk (div_le_div_of_nonneg_right h hv.le) h

theorem smul (a : Average A k C V) (c : ℂ) :
    Average (c • A) k (‖c‖*C) V := by
  simpa only [Average,←mul_div_assoc] using! Expansion.smul a c

theorem add (a : Average A k C V) (b : Average B k T V) :
    Average (A+B) k (C+T) V := by
  simpa only [Average,add_div] using! Expansion.add a b

theorem mul (a : Average A k C V) (b : Average B l T V) :
    Average (A*B) (k+l) (2*C*T) V := by
  apply (Expansion.mul a b).grow le_rfl
  · exact le_of_eq (by ring)
  · linarith only [mul_nonneg a.positive b.positive]

theorem deriv (a : Average A k C V) (h : Expansion H k K U) :
    Average (comm H A) (2*k) (4*k*K*C) V := by
  have hK := h.positive
  have hC := a.positive
  apply (Expansion.bracket h a).grow
  · omega
  · exact le_of_eq (by ring)
  · linarith only [show 0 ≤ k*K*C by positivity]

theorem small (a : Average A k C V) (b : Average B l T V) :
    ‖comm A B‖ ≤ 2*l*C*T/V :=
  (Expansion.bracket a b).norm.trans_eq (by ring)

theorem scaled (a : Average A k C (R^2)) (hr : 0 < R) :
    Fluctuation ((R:ℂ) • A) k C R := by
  have he := Expansion.smul a (R:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,show R*(C/R^2) = C/R by field_simp,
    mul_comm R C] at he
  exact he

end Average

end Squeezing.Ward
