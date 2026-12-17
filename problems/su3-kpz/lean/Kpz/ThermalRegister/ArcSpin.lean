import Kpz.ThermalRegister.CurrentVariance
import Kpz.ThermalCurrent.VertexQuadraticSingleton
import Kpz.ThermalVertex.Single
import Kpz.ThermalRegister.ArcComparison

/-!
# Transmission through a quadratic gate

Conservation converts the spin kick into the commutator with the site.
The adjoint coercivity estimate then gives a lower bound in terms of
the register variance, without an irreducibility assumption on its spin.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

open Kpz.Profile.Scatter.Gap Kpz.ThermalVertex Kpz.ThermalRegister
open ShortRoot

variable [NeZero d] [Nonempty α] {u a : ℝ}

lemma hn_ms (X : Mat α) :
    hn X ^ 2 = Fintype.card α * ms X := by
  rw [hn_sq,ms,ntr,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

omit [NeZero d] [Nonempty α] in
lemma kick_spin (u : ℝ) (b : Fin N) :
    P.kick u (P.T b) = adM (siteR V b) (P.gate u).R := by
  have he := ad_eq_zero (P.rotate u b).eq
  rw [map_add,ad_skew _ (siteR _ _),← sub_eq_add_neg,sub_eq_zero] at he
  exact he

lemma spin_transmitted (hv : 0 < V.cT) (hr : Rapid V s h u)
    (hm : Mode V (P.gate u) a) (b : Fin N) :
    G.Cadj * Response.variance P ≤ 96 * u^2 * a := by
  have he := P.kick_gap (Nat.zero_lt_of_lt b.isLt) hv hr.coercive (P.spin_mem b)
  have hw := width_pos s P.pos
  have hu : 0 < u := by linarith [hr.large]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r_pos s P.pos u).le
      (r_quadratic P.pos (u := u) (by linarith [hr.large])) 2) (show (0:ℝ) ≤ 12 by norm_num))
    (sq_nonneg (hn (P.kick u (P.T b))))
  replace he := he.trans hh
  have ht : ms (P.T b) = Response.variance P := by
    rw [ms,P.hermT,Response.trace_orth,ite_eq_left rfl,Complex.ofReal_re]
  rw [P.kick_spin,hn_ms,hn_ms,ht,hm.change,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] at he
  have hd := NeZero.pos d
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)*V.cT*u^2*Fintype.card α from by positivity)
  linarith only [he]

lemma spin_retained (hv : 0 < V.cT) (hr : Rapid V s h u)
    (hm : Mode V (P.gate u) a) (b : Fin N) :
    a ≤ 1/32 := by
  let Z := (P.gate u).R - 1
  let X : PairM α (Fin d) := siteR V b
  have hd : hn (adM X (P.gate u).R) ≤ hn X * (1/4) := by
    have he : adM X (P.gate u).R = X * Z - Z * X := by
      rw [ad_apply]
      unfold Z
      rw [Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one]
      abel
    rw [he]
    refine (sub_hn _ _).trans ((add_le_add (right_hn _ _) (left_hn _ _)).trans ?_)
    have hm' : ‖Z‖ ≤ 1/8 := P.gate_near hr.large
    nlinarith [hn_nonneg X]
  have hh := pow_le_pow_left₀ (hn_nonneg _) hd 2
  unfold X at hh
  rw [mul_pow,hn_ms,hn_ms,hm.change,site_ms] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (α × Fin d):ℝ)*V.cT from by positivity)
  linarith only [hh]


open Kpz.ThermalTransport Kpz.ThermalState Kpz.Rows.Finite Turn

variable {Λ : ℝ}

def allowance (G : LieAlg N) (Λ : ℝ) :=
  min (1/2) (G.Cadj/(192*N*Λ^2))

lemma allowance_pos (b : Fin N) (G : LieAlg N) (hΛ : 0 < Λ) : 0 < allowance G Λ := by
  have hh := G.Cadj_pos
  have hn := Nat.zero_lt_of_lt b.isLt
  unfold allowance
  positivity

theorem spin_loss (hv : 0 < V.cT) (hs : 1 ≤ s) (hΛ : 0 < Λ)
    (hr : Rapid V s h (Λ*s)) (hz : (s:ℝ)^2 ≤ 2*N*Response.variance P)
    (hm : Mode V (P.gate (Λ*s)) a) (b : Fin N) :
    |1-a| ≤ 1 - allowance G Λ := by
  have hn := Nat.zero_lt_of_lt b.isLt
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hh := P.spin_retained hv hr hm b
  rw [abs_of_nonneg (by linarith : 0 ≤ 1-a)]
  apply sub_le_sub_left
  refine le_trans (min_le_right _ _) ?_
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hs' 2)
  have hl := mul_le_mul_of_nonneg_left hz G.Cadj_pos.le
  have hk := mul_le_mul_of_nonneg_left (P.spin_transmitted hv hr hm b)
    (show (0:ℝ) ≤ 2*N by positivity)
  linarith only [hl,hk]

theorem spin_gap (hv : 0 < V.cT) (hV : SingleSpin V) (b : Fin N) (hs : 1 ≤ s) (hΛ : 0 < Λ)
    (hr : Rapid V s h (Λ*s)) (hz : (s:ℝ)^2 ≤ 2*N*Response.variance P)
    (hc : P.Cubic) {m : ℕ}
    (hsize : rotationCost V h * (1+(m:ℝ))^2 ≤ allowance G Λ / 2 * s) :
    Gap (P.gate (Λ*s)) V m (1 - allowance G Λ / 2) := by
  have hu : (s:ℝ) ≤ Λ*s := by
    have ht := hr.large
    unfold width at ht
    linarith [P.pos,(Nat.cast_nonneg s : 0 ≤ (s:ℝ))]
  obtain ⟨a,hm⟩ := exists_mode_of_comm (R:=P.gate (Λ*s)) (t:=P.T) (P.rotate _) hV hv b
  have hl := P.spin_loss hv hs hΛ hr hz hm b
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hk := rotationCost_nonneg hv P.pos
  intro n E he X ha ho M hM hx i
  have ht : ‖sweep (P.gate (Λ*s)) E (X i) - ((1-a:ℝ):ℂ) • X i‖ ≤
      rotationCost V h * (1+(E.card:ℝ))^2 / s * M := by
    have hq : ptrA ((P.gate (Λ*s)).Rᴴ * siteHom α _ (V.T i) * (P.gate (Λ*s)).R) =
        ((1-a:ℝ):ℂ) • V.T i := hm i
    rw [sweep_apply,← amplify_mode hv X i hq,← ptrA_sub']
    exact (norm_ptrA _).trans (P.compare_pass hv hc hs hu ha ho hM hx i)
  refine (norm_le_norm_sub_add _ (((1-a:ℝ):ℂ) • X i)).trans ((add_le_add ht
    ((norm_smul _ _).le.trans (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)))).trans ?_)
  rw [← add_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ hM
  have hp : rotationCost V h * (1+(E.card:ℝ))^2 / s ≤ allowance G Λ / 2 := by
    rw [div_le_iff₀ hs']
    exact (show _ ≤ rotationCost V h * (1+(m:ℝ))^2 by gcongr).trans hsize
  linarith only [hl,hp]

end Kpz.ThermalCurrent.Quadratic

