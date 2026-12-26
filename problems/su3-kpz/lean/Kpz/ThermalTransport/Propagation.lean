import Kpz.ThermalTransport.Flow
import Kpz.ThermalTransport.Coefficient

/-!
# Propagation of thermal clustering

A short time step expands a local operator into commutators, costing a
factor exponential in the support radius. Interpolating with the
time-independent Hilbert space bound restores the original support cost
and halves the decay rate. We can therefore use a fixed step size for
arbitrarily many steps. On any given bounded interval the resulting
decay rate is strictly positive.
-/

noncomputable section

open Kpz.Setting Real
open scoped InnerProductSpace

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {f : Yangian.One d} (G : GibbsLimit η β f)

/-- A uniform thermal correlation estimate with support cost $b$ and
spatial decay rate $c$ at time $t$. -/
def Bound (D b c t : ℝ) : Prop :=
  ∀ v w : Loc d, ∀ r s, Supported v r → Supported w s → ∀ m : ℤ,
    ‖⟪G.form.embed v,G.form.T m (G.form.U t (G.form.embed w))⟫_ℂ‖ ≤
      D * b^(r+s) * ‖v‖ * ‖w‖ * exp (-(c * |(m:ℝ)|))

theorem initial : G.Bound (G.C^2) (4*G.B) G.rate 0 := by
  intro v w r s hv hw m
  rw [G.form.group.zero,one_apply_eq_self,G.form.T_embed,G.inner_embed]
  refine (G.cluster v w r s hv hw m).trans ?_
  have hB := G.B_pos
  gcongr
  linarith

theorem crude (t : ℝ) : G.Bound (G.C^2) G.B 0 t := by
  intro v w r s hv hw m
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map,G.form.group.norm_map,zero_mul,neg_zero,exp_zero,mul_one]
  have hC := G.form.C_pos
  have hB := G.form.B_pos
  refine (mul_le_mul (G.form.norm_embed v hv) (G.form.norm_embed w hw)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [pow_add]
  simp only [form]
  exact le_of_eq (by ring)

private lemma sum_step {A D V W E : ℝ} {r s n : ℕ} {a b z : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hV : 0 ≤ V) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hz : 0 ≤ z) (hsmall : A*z ≤ 1/2)
    (h : a*b ≤ 2 * 4^s * z^n * W) :
    a * (D * A^(r+(s+n)) * V * b * E) ≤
      2 * D * (4*A)^(r+s) * V * W * E * (1/2)^n := by
  calc
    _ = (D * A^(r+s) * V * E * A^n) * (a*b) := by
      rw [← add_assoc,pow_add]; ring
    _ ≤ (D * A^(r+s) * V * E * A^n) * (2 * 4^s * z^n * W) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * D * (4^s * A^(r+s)) * V * W * E * (A*z)^n := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [mul_pow (4:ℝ)]
      gcongr
      · norm_num
      · omega

/-- On a fixed short interval the new estimate costs a factor four in
the support base. -/
theorem advance {D c t u : ℝ} (hD : 0 ≤ D) (h : G.Bound D (4*G.B) c t)
    (hu : |u| ≤ 1/(32*η.M*G.B)) :
    G.Bound (4*D) (16*G.B) c (t+u) := by
  intro v w r s hv hw m
  have hM := η.M_pos
  have hB := G.B_pos
  have hu' : |u| < (1 / (2*η.M) / G.B) / 2 := by
    refine lt_of_le_of_lt hu ?_
    field_simp
    linarith
  have hsmall : 4*G.B*(4*η.M*|u|) ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  let E := exp (-(c * |(m:ℝ)|))
  let L := 2 * D * (4*(4*G.B))^(r+s) * ‖v‖ * ‖w‖ * E
  have hs : HasSum (fun n : ℕ => L * ((1:ℝ)/2)^n) (L*2) := by
    simpa only [show (1-(1:ℝ)/2)⁻¹ = 2 by norm_num] using (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
      (by norm_num)).mul_left L
  have hi := (((G.form.series w hu').mapL (G.form.U t)).mapL
    (G.form.T m).toContinuousLinearMap).mapL (innerSL ℂ (G.form.embed v))
  rw [G.form.group.add,mul_apply_eq_comp]
  have hl : L*2 = 4 * D * (16*G.B)^(r+s) * ‖v‖ * ‖w‖ * E := by
    unfold L
    rw [show 4*(4*G.B) = 16*G.B by ring]; ring
  rw [← hl]
  refine hi.norm_le_of_bounded hs fun n => ?_
  change ‖⟪G.form.embed v,G.form.T m (G.form.U t (ec u n • G.form.embed ((η.Kloc^n) w)))⟫_ℂ‖ ≤ _
  rw [map_smul,map_smul,inner_smul_right,norm_mul]
  refine (mul_le_mul_of_nonneg_left (h v _ r (s+n) hv (hw.power η n) m)
    (norm_nonneg _)).trans ?_
  exact sum_step (by positivity) hD (norm_nonneg _) (norm_nonneg _) (exp_pos _).le
    (by positivity) hsmall (hw.coefficient η u n)

private lemma interpolate {D B C V W a X : ℝ} {n : ℕ}
    (hD : C^2 ≤ D) (hB : 0 ≤ B) (hV : 0 ≤ V) (hW : 0 ≤ W) (hX : 0 ≤ X)
    (hu : X ≤ C^2 * B^n * V * W)
    (hd : X ≤ 4 * D * (16*B)^n * V * W * exp a) :
    X ≤ 2 * D * (4*B)^n * V * W * exp (a/2) := by
  have hD' := (sq_nonneg C).trans hD
  rw [← sq_le_sq₀ hX (by positivity)]
  have hl : X ≤ D * B^n * V * W := hu.trans (by gcongr)
  refine (show X^2 = X * X by ring).le.trans ?_
  refine (mul_le_mul hl hd hX (by positivity)).trans ?_
  have he : exp (a/2)^2 = exp a := by rw [sq,← exp_add,add_halves]
  have hp : ((4*B : ℝ)^n)^2 = B^n * (16*B)^n := by
    rw [← mul_pow,← pow_mul,mul_comm n,pow_mul,show (4*B)^2 = B*(16*B) by ring]
  rw [mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,he,hp]
  exact le_of_eq (by ring)

/-- Interpolation with unitarity restores a support cost independent of time. -/
theorem step {D c t u : ℝ} (hD : G.C^2 ≤ D) (h : G.Bound D (4*G.B) c t)
    (hu : |u| ≤ 1/(32*η.M*G.B)) :
    G.Bound (2*D) (4*G.B) (c/2) (t+u) := by
  intro v w r s hv hw m
  have hc := G.crude (t+u) v w r s hv hw m
  rw [zero_mul,neg_zero,exp_zero,mul_one] at hc
  rw [show -(c/2 * |(m:ℝ)|) = -(c * |(m:ℝ)|)/2 by ring]
  exact interpolate hD G.B_pos.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hc
    (G.advance ((sq_nonneg _).trans hD) h hu v w r s hv hw m)

theorem steps (n : ℕ) {u : ℝ} (hu : |u| ≤ 1/(32*η.M*G.B)) :
    G.Bound (2^n*G.C^2) (4*G.B) (G.rate/2^n) (n*u) := by
  induction n with
  | zero => simpa using G.initial
  | succ n ih =>
    have hd : G.C^2 ≤ 2^n*G.C^2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ' (2:ℝ) n,mul_assoc,
      show G.rate / (2 * 2^n) = G.rate / 2^n / 2 by rw [div_div,mul_comm]]
    exact G.step hd ih hu

/-- Positive exponential decay on any compact interval of times, with
a rate that can depend on that interval. -/
theorem propagation (R : ℝ) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ t, |t| ≤ R → G.Bound D (4*G.B) c t := by
  have hM := η.M_pos
  have hB := G.B_pos
  have hC := G.C_pos
  have hc := G.decay
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (R*(32*η.M*G.B)))
  have hpos : (0:ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  refine ⟨2^n*G.C^2,G.rate/2^n,by positivity,by positivity,fun t ht => ?_⟩
  have hu : |t/n| ≤ 1/(32*η.M*G.B) := by
    rw [abs_div,abs_of_pos hpos,div_le_div_iff₀ hpos (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
      ((le_max_right _ _).trans hn.le)
  simpa only [mul_div_cancel₀ _ hpos.ne'] using G.steps n hu

end Kpz.ThermalTransport.GibbsLimit
