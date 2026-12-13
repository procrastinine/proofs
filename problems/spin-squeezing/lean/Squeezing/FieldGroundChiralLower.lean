module

public import Squeezing.FieldGroundChiralBond

@[expose] public section

/-!
# Two-sided squeezing law with inhomogeneous bond phases

At a bounded total exchange strength per spin, and with the usual
inverse-volume coefficient of the collective Ising interaction, the
transverse sum rule forces the same field dependence as the upper
bound. This argument does not require a gap or spin reversal.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange ChargeWave Conjecture HybridCasimir
  HybridQuench ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {H : Op N} {e h a L D m q : ℝ} {ψ : Space N}

theorem double_add (A B X : Op N) (v : Space N) :
    expval (comm X (comm (A+B) X)) v =
      expval (comm X (comm A X)) v + expval (comm X (comm B X)) v := by
  have he : comm X (comm (A+B) X) = comm X (comm A X) + comm X (comm B X) := by
    change X*((A+B)*X-X*(A+B))-((A+B)*X-X*(A+B))*X =
      (X*(A*X-X*A)-(A*X-X*A)*X) + (X*(B*X-X*B)-(B*X-X*B)*X)
    simp only [add_mul,mul_add,sub_mul,mul_sub]
    abel
  rw [he,expval,add_apply,inner_add_right,Complex.add_re]
  rfl

theorem double_penalty (A : Op N) (a : ℝ) (v : Space N) :
    expval (comm (jy N) (comm (system A a) (jy N))) v =
      expval (comm (jy N) (comm A (jy N))) v + 2*a*(‖jx N v‖^2-‖jz N v‖^2) := by
  have hz : Rotational (0:Op N) := by
    refine ⟨?_,Commute.zero_left _,Commute.zero_left _,Commute.zero_left _⟩
    intro u w
    change inner ℂ (0:Space N) w = inner ℂ u (0:Space N)
    simp
  have hd := y_double hz a v
  rw [system,zero_add] at hd
  rw [system,double_add,hd]

theorem ratio_le_one (N : ℕ) (ha : 0 ≤ a) (hh : 0 < h) : ratio N a h ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  apply (mul_le_mul_iff_of_pos_left (show 0 < h+a*N by positivity)).mp
  rw [ratio_sq N ha hh,one_pow,mul_one]
  exact le_add_of_nonneg_right (by positivity)

/-- A scaled double-commutator estimate for a general charge-conserving
magnet gives the transverse half of the lower bound. -/
theorem scaled_transverse (gs : Ground (field H (jx N) h) e ψ) (hc : Commute H (jz N))
    (ha : 0 ≤ a) (hh : 0 < h) (hL : 0 ≤ L)
    (hd : expval (comm (jy N) (comm H (jy N))) ψ ≤ L*a*(N:ℝ)^2) :
    ratio N a h * ‖jy N ψ‖^2 ≤ N*Real.sqrt (L+1) := by
  have hM := (abs_le.mp (mean_magnitude ψ gs.unit)).2
  have hM0 := (spin_sign hc).mean_nonneg gs hh
  have hN := Nat.cast_nonneg (α:=ℝ) N
  have hb : expval (comm (jy N) (comm H (jy N))) ψ + h*expval (jx N) ψ ≤
      (L+1)*N*(h+a*N) := by
    linarith only [hd,mul_le_mul_of_nonneg_left hM hh.le,
      mul_nonneg hL (mul_nonneg hh.le hN),mul_nonneg ha (sq_nonneg (N:ℝ)),
      mul_nonneg hh.le hN]
  have hM' : expval (jx N) ψ ≤ N := by linarith only [hM,hN]
  have ht := ((conjugate_moment hc gs hh).trans (mul_le_mul_of_nonneg_left hb hM0)).trans
    (mul_le_mul_of_nonneg_right hM' (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_of_pos_left (show 0 < h+a*N by positivity)).mp
  rw [mul_pow,←mul_assoc,ratio_sq N ha hh,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [ht,show 0 ≤ h*‖jy N ψ‖^4 by positivity]

theorem scaled_floor (gs : Ground (field H (jx N) h) e ψ) (hc : Commute H (jz N))
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hL : 0 ≤ L) (hm : 0 < m)
    (hd : expval (comm (jy N) (comm H (jy N))) ψ ≤ L*a*(N:ℝ)^2)
    (hx : m*N ≤ expval (jx N) ψ) (hv : ‖jz N ψ‖^2 ≤ D*N)
    (hw : squeezeWitness ψ q) :
    1 ≤ q*N ∧ m^2*ratio N a h ≤ 3*(Real.sqrt (L+1)+D)*q := by
  refine ⟨heisenberg gs.unit hw,?_⟩
  have ht := scaled_transverse gs hc ha hh hL hd
  have hs : ratio N a h*(‖jy N ψ‖^2 + ‖jz N ψ‖^2) ≤ (Real.sqrt (L+1)+D)*N := by
    linarith only [ht,hv,mul_le_mul_of_nonneg_right (ratio_le_one N ha hh)
      (sq_nonneg ‖jz N ψ‖)]
  have hq := (readout_cost hw).1
  apply (mul_le_mul_iff_of_pos_right hn).mp
  linarith only [mul_le_mul_of_nonneg_right (cost_floor hn hm gs.unit hx hw)
    (ratio_pos N ha hh).le, mul_le_mul_of_nonneg_left hs hq]

variable {Edge : Type*} [Fintype Edge] (l r : Edge → Fin N) (J : Edge → ℝ)
  (b : Fin N → Bool) (θ : ℝ)

theorem chiral_double (ha : 0 ≤ a) (hs : ∑ i, |J i| ≤ L*a*(N:ℝ)^2)
    (hu : ‖ψ‖ = 1) :
    expval (comm (jy N) (comm (chiral b θ (exchange l r J) a) (jy N))) ψ ≤
      (8*L+1)*a*(N:ℝ)^2 := by
  rw [chiral_bonds,double_penalty]
  have h := form_bound _ ψ |>.trans
    (mul_le_mul_of_nonneg_right (bonds_transverse b θ l r J hs) (sq_nonneg ‖ψ‖))
  rw [hu,one_pow,mul_one] at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (x_norm hu) 2) ha,
    mul_nonneg ha (sq_nonneg ‖jz N ψ‖),mul_nonneg ha (sq_nonneg (N:ℝ))]

/-- Every perpendicular readout in every field ground state obeys the
same field threshold, including at a level crossing. -/
theorem chiral_exchange_floor (hJ : ∀ i, 0 ≤ J i)
    (gs : Ground (field (chiral b θ (exchange l r J) a) (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (ha : 0 ≤ a) (hh : 0 < h) (hθ : |θ| ≤ 1/8)
    (hs : 48*a ≤ h*N) (hL : 0 ≤ L) (hb : ∑ i, |J i| ≤ L*a*(N:ℝ)^2)
    (hw : squeezeWitness ψ q) :
    1 ≤ q*N ∧ ratio N a h ≤ 192*(Real.sqrt (8*L+1+1)+8)*q := by
  obtain ⟨hx,hv,_⟩ := chiral_exchange l r J b θ hJ gs hn ha hh hθ hs
  have hN : (1:ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N from Nat.succ_le_of_lt (by exact_mod_cast hn))
  have hz : ‖jz N ψ‖^2 ≤ 8*N := by
    linarith only [hv,hN,mul_le_mul_of_nonneg_left (ratio_le_one N ha hh) hn.le]
  have hy := chiral_double l r J b θ ha hb gs.unit
  have hc := chiral_charge b θ (Rotational.exchange l r J) a
  have h := scaled_floor gs hc hn ha hh (by positivity : 0 ≤ 8*L+1)
    (by norm_num : (0:ℝ)<1/8) hy (by linarith only [hx]) hz hw
  exact ⟨h.1,by linarith only [h.2]⟩

end Squeezing.FieldGround
