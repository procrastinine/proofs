module

public import Squeezing.FieldGroundSpin
public import Squeezing.WardResponse
public import Squeezing.SpinLimit

@[expose] public section

/-!
# The conjugate spin in a symmetry-breaking field

Conservation of Q gives the whole vector (Hₕ−E)Qψ, not only its
expectation against Qψ. Testing it against iYψ and applying the energy
Cauchy inequality bounds the second moment of the conjugate spin Y.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {E h : ℝ} {ψ : Space N}

theorem y_symmetric (N : ℕ) : (jy N).toLinearMap.IsSymmetric :=
  fun v w => transverse_symmetric 1 0 v w

theorem transition (g : Ground H E ψ) (A : Op N) :
    above H E (A ψ) = comm H A ψ := by
  change H (A ψ) - (E:ℂ) • A ψ = H (A ψ) - A (H ψ)
  rw [g.eigen, map_smul]

theorem charge_transition (hc : Commute H (jz N)) (g : Ground (field H (jx N) h) E ψ) :
    above (field H (jx N) h) E (jz N ψ) = (h:ℂ) • (Complex.I • jy N ψ) := by
  have he : H (jz N ψ) = jz N (H ψ) := congrArg (fun A : Op N => A ψ) hc.eq
  have hz : jz N (jx N ψ) - jx N (jz N ψ) = Complex.I • jy N ψ :=
    congrArg (fun A : Op N => A ψ) (spin_algebra N).2.2
  rw [transition g]
  change H (jz N ψ) - (h:ℂ) • jx N (jz N ψ) - jz N (H ψ - (h:ℂ) • jx N ψ) = _
  rw [map_sub, map_smul, he, ← hz, smul_sub]
  abel

theorem charge_energy (hc : Commute H (jz N)) (g : Ground (field H (jx N) h) E ψ) :
    2*expval (above (field H (jx N) h) E) (jz N ψ) = h*expval (jx N) ψ := by
  rw [above_form, ← double_commutator _ _ _ _ g.symmetric (z_symmetric N) g.eigen,
    charge_commutator h hc (spin_frequency N)]
  change (inner ℂ ψ ((h:ℂ) • jx N ψ)).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem y_energy (g : Ground (field H (jx N) h) E ψ) :
    2*expval (above (field H (jx N) h) E) (jy N ψ) =
      expval (comm (jy N) (comm H (jy N))) ψ + h*expval (jx N) ψ := by
  have hc (v : Space N) :
      comm (field H (jx N) h) (jy N) v = comm H (jy N) v - (h:ℂ) • (Complex.I • jz N v) := by
    have hx : jx N (jy N v) - jy N (jx N v) = Complex.I • jz N v :=
      congrArg (fun A : Op N => A v) (spin_algebra N).1
    change H (jy N v) - (h:ℂ) • jx N (jy N v) - jy N (H v - (h:ℂ) • jx N v) =
      H (jy N v) - jy N (H v) - (h:ℂ) • (Complex.I • jz N v)
    rw [map_sub, map_smul, ← hx, smul_sub]
    abel
  have hy : jy N (jz N ψ) - jz N (jy N ψ) = Complex.I • jx N ψ :=
    congrArg (fun A : Op N => A ψ) (spin_algebra N).2.1
  have hd : comm (jy N) (comm (field H (jx N) h) (jy N)) ψ =
      comm (jy N) (comm H (jy N)) ψ + (h:ℂ) • jx N ψ := by
    change jy N (comm (field H (jx N) h) (jy N) ψ) -
      comm (field H (jx N) h) (jy N) (jy N ψ) =
      jy N (comm H (jy N) ψ) - comm H (jy N) (jy N ψ) + (h:ℂ) • jx N ψ
    rw [hc, hc, map_sub, map_smul, map_smul, sub_eq_iff_eq_add.mp hy, smul_add, smul_add,
      smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, smul_neg]
    abel
  rw [above_form, ← double_commutator _ _ _ _ g.symmetric (y_symmetric N) g.eigen,
    expval, hd, inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem mixed_energy (hc : Commute H (jz N)) (g : Ground (field H (jx N) h) E ψ) :
    (inner ℂ (Complex.I • jy N ψ) (above (field H (jx N) h) E (jz N ψ))).re =
      h * ‖jy N ψ‖^2 := by
  rw [charge_transition hc g, inner_smul_right, Complex.re_ofReal_mul, norm_square,
    norm_smul, Complex.norm_I, one_mul]

/-- In particular an extensive transverse double commutator gives an
upper bound of order N/√h on the transverse second moment. -/
theorem conjugate_moment (hc : Commute H (jz N)) (g : Ground (field H (jx N) h) E ψ)
    (hh : 0 < h) :
    4*h*‖jy N ψ‖^4 ≤ expval (jx N) ψ *
      (expval (comm (jy N) (comm H (jy N))) ψ + h*expval (jx N) ψ) := by
  let B := above (field H (jx N) h) E
  have hp (v : Space N) : 0 ≤ expval B v := by
    rw [show B = _ from rfl, above_form]
    exact sub_nonneg.mpr (g.minimum v)
  have hm := form_cauchy (above_symmetric g.symmetric E) hp (jz N ψ) (Complex.I • jy N ψ)
  rw [mixed_energy hc g] at hm
  have hi : expval B (Complex.I • jy N ψ) = expval B (jy N ψ) := by
    rw [complex_scaled_form, Complex.norm_I, one_pow, one_mul]
  have hs := pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow (Real.sqrt _), Real.sq_sqrt (hp _), Real.sq_sqrt (hp _), hi] at hs
  have ht := congrArg₂ (· * ·) (charge_energy hc g) (y_energy g)
  apply (mul_le_mul_iff_of_pos_left hh).mp
  unfold B at hs
  linarith only [hs, ht]

end Squeezing.FieldGround
