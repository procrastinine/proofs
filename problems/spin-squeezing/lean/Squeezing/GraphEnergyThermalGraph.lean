module

public import Squeezing.GraphEnergyThermalEquivalence
public import Squeezing.GraphDynamicsXXZ

@[expose] public section

/-!
# Thermal control for charge-conserving graph Hamiltonians

The total-spin coercivity bound yields a positive thermodynamic
stiffness for nonnegative rotational exchange. It also permits negative
exchange whenever the lower error is less than half the graph gap.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open GraphDynamics CollectiveTraces QuarticThermal Filter
open scoped Topology

variable {N : ℕ} {K H A : Op N} {x z P : Mat N} {p : Parameters}
  {a c C u R w t κ Jz : ℝ}

def upperScale (p : Parameters) := 2*p.M + (p.J+p.B)/2

def errorScale (p : Parameters) := (penalty (p.J-p.δ) + penalty p.B)/2

theorem errorScale_pos (p : Parameters) : 0 < errorScale p :=
  div_pos (add_pos (penalty_pos _) (penalty_pos _)) (by norm_num)

theorem model_form (K : Op N) (J a : ℝ) (x z : Mat N) (v : Space N) :
    expval (model K J a x z) v =
      expval K v + J/2*expval (deficit N) v - 1/2*expval (V x x z) v +
        a/2/N*expval ((jz N)^2) v := by
  rw [model,form_add,generator_form,GraphCost.ideal,expval_rsmul]
  ring

theorem control (h : Admissible p K x z) (ha : 0 < a) (hl : κ < p.δ/2)
    (hk : ∀ v, -κ * expval (deficit N) v ≤ expval K v) :
    Control (model K p.J a x z) (p.δ/2-κ) (upperScale p) (a/2)
      (errorScale p * cost x x z) 0 := by
  have hp := p.positive
  have hj := p.J_pos
  have hb := p.bound
  have hr : 0 < cost x x z := lt_of_lt_of_le zero_lt_one (cost_one _ _ _)
  refine ⟨h.size,model_symm h.exchange.rotation _ _ _ _,sub_pos.mpr hl,
    by unfold upperScale; positivity,by positivity,mul_nonneg (errorScale_pos p).le hr.le,?_,?_⟩
  · intro v hv
    have hu := upper h.size p.cap_pos h.xy h.xy h.axial v
    rw [hv,one_pow,mul_one] at hu
    rw [model_form,errorScale]
    linarith only [hu,hk v,mul_pos (penalty_pos p.B) hr]
  intro v hv
  have hu := absolute h.size hb h.xyNorm h.xyNorm h.axialNorm v
  rw [hv,one_pow,mul_one] at hu
  rw [model_form,errorScale,upperScale]
  linarith only [(abs_le.mp hu).1,h.exchange.upper v,mul_pos (penalty_pos (p.J-p.δ)) hr,
    mul_le_mul_of_nonneg_left (deficit_half h.size v) hp]

theorem positive_control (h : Admissible p K x z) (ha : 0 < a) (hk : 0 ≤ K) :
    Control (model K p.J a x z) (p.δ/2) (upperScale p) (a/2)
      (errorScale p * cost x x z) 0 := by
  have hh := control h ha (half_pos p.gap_pos) (fun v => by
    rw [neg_zero,zero_mul]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hk).re_inner_nonneg_right v)
  rwa [sub_zero] at hh

theorem signed_control (h : Admissible p K x z) (ha : 0 < a) (hk : 4*p.κ < p.δ) :
    Control (model K p.J a x z) (p.δ/2-2*p.κ) (upperScale p) (a/2)
      (errorScale p * cost x x z) 0 := by
  apply control h ha (by linarith)
  intro v
  linarith only [h.exchange.lower v,
    mul_le_mul_of_nonneg_left (deficit_half h.size v) p.negative]

theorem Control.remove_offset (h : Control H c C u R w) (ht : H = A + (t:ℂ) • (1:Op N)) :
    Control A c C u R (w-t) := by
  have hs : A.toLinearMap.IsSymmetric := by
    intro v y
    have hx : inner ℂ (H v) y = inner ℂ v (H y) := h.symmetric v y
    rw [ht,add_apply,add_apply,smul_apply,smul_apply,one_apply_eq_self,one_apply_eq_self,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hx
    exact add_right_cancel hx
  have he (v) (hv : ‖v‖=1) : expval A v - (w-t) = expval H v - w := by
    rw [ht,form_add,expval_rsmul,eval_one,hv,one_pow,mul_one]
    ring
  exact ⟨h.size,hs,h.positive,h.bound,h.axial,h.radius,
    fun v hv => (h.lower _ hv).trans_eq (he v hv).symm,
    fun v hv => (he v hv).trans_le (h.upper _ hv)⟩

theorem xxz_control (h : Admissible p K (residual P p.J) (residual P Jz))
    (ha : Jz < p.J) (hk : 0 ≤ K) :
    Control (xxz K p.J Jz P) (p.δ/2) (upperScale p) ((p.J-Jz)/2)
      (errorScale p * xxzCost P p.J Jz) (-offset N p.J) := by
  have hh := (positive_control h (sub_pos.mpr ha) hk).remove_offset (model_eq _ _ _ _)
  rw [zero_sub] at hh
  exact hh

theorem xxz_charge (hk : Rotational K) (J Jz : ℝ) (P : Mat N) :
    Commute (xxz K J Jz P) (jz N) :=
  hk.z.sub_left (HybridQuench.commute_scalar (V_charge _ _) _)

section Sequences
variable {n : ℕ → ℕ} {L : ∀ k, Op (n k+2)} {X Z : ∀ k, Mat (n k+2)}

theorem graph_control (h : Graphs p L X Z) (ha : 0 < a) (hk : ∀ᶠ k in atTop, 0 ≤ L k)
    (hr : Tendsto (fun k => budget X Z k / ((n k+2:ℕ):ℝ)) atTop (𝓝 0)) :
    Family (N:=fun k => n k+2) (GraphDynamics.family L p.J a X Z) (p.δ/2)
      (upperScale p) (a/2) (fun k => errorScale p * budget X Z k) (fun _ => 0) := by
  refine ⟨tendsto_atTop_mono (fun k => Nat.le_add_right _ 2) h.size,?_,?_⟩
  · filter_upwards [h.bonds,hk] with k hh hp
    exact positive_control hh ha hp
  simpa only [mul_zero,mul_div_assoc] using hr.const_mul (errorScale p)

end Sequences

theorem Control.planar {β : ℝ} (h : Control H c C u R w) (hβ : 0 < β) :
    β*min c u*(1/4 - gibbs H (HybridGibbs.planar N) β/(N:ℝ)^2) ≤
      2*Real.exp (-(β*c/4)) + (4*Real.log (N+1) + 2*β*(2*R+u))/N := by
  have hh := h.low_shortfall hβ
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.size
  have hn' : (0:ℝ)<N := by linarith
  have hi := (gibbs_density h.symmetric β).identity h.size
  rw [Velocity.Pointer.base_mean h.symmetric] at hi
  have he : (1/4 - gibbs H (HybridGibbs.planar N) β/(N:ℝ)^2) =
      (shortfall (Velocity.Pointer.base H β)-1/2)/N := by
    field_simp
    linarith only [hi]
  rw [he,←mul_div_assoc,div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  linarith only [hh,mul_le_mul_of_nonneg_left (div_le_self h.axial.le hn) hβ.le,
    mul_nonneg hβ.le (lt_min h.positive h.axial).le]

theorem Family.planar_lower {n : ℕ → ℕ} {T : ∀ k, Op (n k)} {r W : ℕ → ℝ}
    (f : Family T c C u r W) {β a : ℝ} (hβ : 0 < β)
    (ha : 2*Real.exp (-(β*c/4)) < β*min c u*(1/4-a)) :
    ∀ᶠ k in atTop, a*(n k:ℝ)^2 < gibbs (T k) (planar (n k)) β := by
  have hs := (f.error β).const_mul 2
  rw [mul_zero] at hs
  filter_upwards [f.form,hs.eventually (gt_mem_nhds (sub_pos.mpr ha))] with k h ht
  have hn : (0:ℝ)<n k := by exact_mod_cast h.size
  rw [←lt_div_iff₀ (by positivity : 0 < (n k:ℝ)^2)]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hβ.le (lt_min h.positive h.axial).le)
  rw [←mul_div_assoc] at ht
  rw [show 2*(2*Real.log (n k+1)+β*(2*r k+u)) =
    4*Real.log (n k+1)+2*β*(2*r k+u) by ring] at ht
  linarith only [ht,h.planar hβ]

end Squeezing.GraphEnergy.Thermal
