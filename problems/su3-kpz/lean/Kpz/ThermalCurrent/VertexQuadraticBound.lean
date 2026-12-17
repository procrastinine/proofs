import Kpz.ThermalCurrent.VertexQuadraticEnds
import Kpz.Yangian.QuadraticCost
import Kpz.ThermalRegister.CurrentQuadratic

/-!
# Quadratic endpoint estimates at large rapidity

The leading term of the transfer matrix is scalar. Removing its
derivative before applying the train estimate gives a bound of order
s/u² and retains both derivatives with respect to the scaled letters.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}

variable [Nonempty α] {H : Two d} {σ : ℝ} {y : Fin N → ℝ} {C : ℝ}
    (P : Quadratic V α s h)

def smallTangent (σ u : ℝ) :=
  (((σ/2:ℝ):ℂ) * (r s h u:ℂ)⁻¹) •
    ((s:ℂ) • leading P + (-(2*(u:ℂ))) • ((P.gate u).R - 1))

omit [NeZero d] [Nonempty α] in
private lemma tangent_eq (hs : 1 ≤ s) :
    smallTangent P σ u =
    (((σ/2:ℝ):ℂ) • (r s h u:ℂ)⁻¹ • P.tangent u) -
      (((σ/2:ℝ):ℂ)*(r s h u:ℂ)⁻¹*(2*(u:ℂ))) • (P.gate u).R := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hs)
  have hm : (s:ℂ) • leading P = Complex.I • P.W := by
    rw [leading,scaled,ite_eq_right (by decide),smul_comm,smul_smul (s:ℂ),mul_inv_cancel₀ hs',one_smul]
  rw [smallTangent,hm,tangent]
  module

omit [NeZero d] [Nonempty α] in
private lemma spin_tangent (hs : 1 ≤ s) (i : Fin N) :
    Commute (smallTangent P σ u)
      (auxHom α (Fin d) (P.T i) + siteHom α (Fin d) (V.T i)) := by
  rw [tangent_eq P hs,tangent]
  exact ((((Commute.one_left _).smul_left _).add_left
    ((P.W_total i).smul_left _)).smul_left _ |>.smul_left _).sub_left
    ((P.rotate u i).smul_left _)

omit [NeZero d] [Nonempty α] in
private lemma tangent_bound (hs : 1 ≤ s) (hu : (s:ℝ) ≤ u)
    (hp : Expansion (alphabet P) (s:ℝ)⁻¹ ((s:ℝ)/u) C (P.gate u) (leading P)) :
    Smooth (lift (alphabet P) (Fin d)) (s:ℝ)⁻¹ (smallTangent P σ u)
      ((1+|σ|)*5*(d:ℝ)^2*C*((s:ℝ)/u)^2) := by
  unfold smallTangent
  refine (((hp.main.joint.smul (s:ℂ)).add (hp.shift.joint.smul (-(2*(u:ℂ))))).smul _).mono
    hp.width ?_
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hu' := lt_of_lt_of_le (zero_lt_one.trans_le hs') hu
  have hr := r_pos s P.pos u
  have he := hp.nonneg
  have hr' : u^2 ≤ r s h u := by
    refine le_trans ?_ (r_lower s h u)
    unfold width
    nlinarith [P.pos]
  rw [norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hr,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    Complex.norm_natCast,norm_neg,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hu']
  calc
    _ = |σ|/2 * (r s h u)⁻¹ * (5*(d:ℝ)^2*C*s) := by field_simp; ring
    _ ≤ (1+|σ|) * (u^2)⁻¹ * (5*(d:ℝ)^2*C*((s:ℝ)^2)) := by
      have ha : |σ|/2 ≤ 1+|σ| := by linarith [abs_nonneg σ]
      have hb : (s:ℝ) ≤ (s:ℝ)^2 := by nlinarith
      gcongr
    _ = _ := by rw [div_pow]; ring

theorem coupling (hv : 0 < V.cT) (hh : 0 < h)
    (Q : RationalSquare V) (he : η.h = toCfg H)
    (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H σ (V.act y)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
       {s : ℕ} (P : Quadratic V α s h), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u →
       ∃ E, Ends η (P.gate u) P.T V.T (alphabet P) (s:ℝ)⁻¹ (K*((s:ℝ)/u)^2) E := by
  obtain ⟨C,hC,hp⟩ := expansions hv hh
  let B := 2*C*(d:ℝ)^2 + 1
  let D := (1+|σ|)*5*(d:ℝ)^2*C
  have hc := zero_lt_one.trans_le hC
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  refine ⟨4*B*D,by unfold B D; positivity,?_⟩
  intro α _ _ _ s P hs u hu
  have hx := hp P hs u hu
  have hr : Smooth (lift (alphabet P) (Fin d)) (s:ℝ)⁻¹ (P.gate u).R B := by
    have hr' := hx.shift.joint.add (one_smooth _ hx.width)
    rw [sub_add_cancel] at hr'
    refine hr'.mono hx.width ?_
    unfold B
    rw [← mul_assoc,mul_comm ((d:ℝ)^2)]
    exact add_le_add_left (mul_le_of_le_one_right (by positivity) hx.size) _
  have hj : TraceTrain.Relation H (P.gate u) (smallTangent P σ u) := by
    rw [tangent_eq P hs]
    exact shift (P.physical Q hi hy ht u) _
  rw [mul_assoc (4*B)]
  exact ends he hj P.hermT V.herm (P.rotate u) (spin_tangent P hs) hx.herm hx.width hr
    (tangent_bound P hs hu hx)

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
