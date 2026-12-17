import Kpz.ThermalCurrent.VertexQuadraticEvolution
import Kpz.ThermalCurrent.VertexContract

/-!
# Uniform derivative estimates at the ends of a finite Gibbs chain

The commutators on the auxiliary space commute with the free evolution.
They also preserve one-site support in the physical interval. The cost
of imaginary time therefore applies to all three estimates with the
same constant.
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

private theorem relative_derivative (H X : Mat α) (β t : ℝ) :
    HasDerivAt (fun v : ℝ => relative H (H+X) (v*β))
      ((((-β:ℝ):ℂ) • imaginary H (t*β) X) * relative H (H+X) (t*β)) t := by
  have h₁ (a : ℝ) : HasDerivAt (weight (H+X)) (-(H+X) * weight (H+X) a) a := by
    have hd := hasDerivAt_weight (H+X) a
    rwa [Matrix.mul_neg,(commute_weight (H+X) a (Commute.refl _)).eq,← Matrix.neg_mul] at hd
  have ht : HasDerivAt (fun v : ℝ => v*β) β t := by simpa using (hasDerivAt_id' t).mul_const β
  refine (((hasDerivAt_weight_neg H (t*β)).mul (h₁ (t*β))).scomp t ht).congr_deriv ?_
  rw [relative,Matrix.smul_mul,imaginary,Matrix.mul_assoc _ (weight H (t * β)),← Matrix.mul_assoc (weight H (t * β)),
    weight_mul_neg,Matrix.one_mul,Complex.ofReal_neg,neg_smul,Complex.coe_smul]
  simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  module

def lift (L : I → Mat α) (γ : Type) [Fintype γ] [DecidableEq γ] : I → Mat (α × γ) :=
  fun i => auxHom α γ (L i)

omit [NeZero d] in
theorem lift_at {n : ℕ} (i : Fin n) {X : Mat (α × Fin d)}
    (hx : Smooth (lift L (Fin d)) ε X a) :
    Smooth (lift L (Cfg d n)) ε (thA i X) a := by
  have he (j : I) (M : Mat (α × Fin d)) :
      adM (lift L (Cfg d n) j) (thA i M) = thA i (adM (lift L (Fin d) j) M) := by
    rw [lift,ad_apply,ad_apply,map_sub,map_mul,map_mul,lift,thA_aux]
  refine Smooth.of_bounds ((norm_vertex i X).trans hx.norm) (fun j => ?_) (fun j k => ?_)
  · rw [he]
    exact (norm_vertex i _).trans (hx.first j)
  · rw [he,he,sq,mul_assoc]
    exact (norm_vertex i _).trans ((hx.next k).first j)

variable [Nonempty α] {n : ℕ} {i : Fin (n+1)} {A : Joint α d (n+1)}

omit [NeZero d] [Nonempty α] in
private theorem support (h : OnSite i A) (X : Mat α) :
    OnSite i (adM (auxHom α _ X) A) := by
  intro Y hY
  rw [ad_apply]
  have hc : Commute (auxHom α _ X) (siteHom α _ Y) := aux_site_comm _ _
  exact (hc.mul_left (h Y hY)).sub_left ((h Y hY).mul_left hc)

omit [Nonempty α] in
private theorem commute (η : Bond d) (t : ℝ) (X : Mat α) :
    adM (auxHom α _ X) (imaginary (free η α n) t A) =
    imaginary (free η α n) t (adM (auxHom α _ X) A) := by
  have hc : Commute (free η α n) (auxHom α _ X) := (aux_site_comm _ _).symm
  have hi := imaginary_of_commute _ _ t hc
  rw [ad_apply,ad_apply]
  have hs (a b : Joint α d (n+1)) : imaginary (free η α n) t (a-b) =
      imaginary (free η α n) t a - imaginary (free η α n) t b := by
    rw [imaginary,imaginary,imaginary,Matrix.mul_sub,Matrix.sub_mul]
  rw [hs,imaginary_mul,imaginary_mul,hi]

/-- At every interval length the same bound applies at either endpoint. -/
theorem relative_smooth (η : Bond d) (β : ℝ) (he : 0 ≤ ε)
    (hx : Smooth (lift L (Cfg d (n+1))) ε A a) (ho : OnSite i A)
    (ha : |β| * (2 * (a * localityFactor η β)) ≤ 1/2) :
    Smooth (lift L (Cfg d (n+1))) ε
      (relative (free η α n) (free η α n + A) β - 1)
      (12 * (|β| * (2 * (a * localityFactor η β)))) := by
  have he' := smooth_ode (L:=lift L (Cfg d (n+1))) he
    (fun t => relative_derivative (free η α n) A β t)
    (by simp [relative]) (a:=|β| * (2 * (a * localityFactor η β))) ?_ ha
  · simpa only [one_mul] using he'
  intro t ht
  rw [← show ‖((-β:ℝ):ℂ)‖ = |β| by rw [Complex.norm_real,Real.norm_eq_abs,abs_neg]]
  apply Smooth.smul
  have hb (X : Joint α d (n+1)) (ho' : OnSite i X) {b : ℝ} (hm : ‖X‖ ≤ b) :
      ‖imaginary (free η α n) (t*β) X‖ ≤ 2*(b*localityFactor η β) := by
    refine (joint_imaginary_bound η _ X ho').trans ?_
    have ht' : |t * β| ≤ |β| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    have hb' := (norm_nonneg _).trans hm
    unfold localityFactor
    gcongr
  refine Smooth.of_bounds (hb _ ho hx.norm) (fun j => ?_) (fun j k => ?_)
  · rw [show lift L (Cfg d (n+1)) j = auxHom α _ (L j) from rfl,commute]
    exact (hb _ (support ho _) (hx.first j)).trans_eq (by ring)
  · unfold lift
    rw [commute,commute]
    exact (hb _ (support (support ho _) _) ((hx.next k).first j)).trans_eq (by ring)

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
