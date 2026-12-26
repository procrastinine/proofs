import Kpz.ThermalOrder.MeanTransport
import Kpz.ThermalOrder.Centralizer
import Kpz.ThermalOrder.RationalBond

/-!
# Spins that a field rotates spread at most diffusively

A field in the direction `p` of a simple Lie algebra leaves the spins that commute with it conserved in the state. The other spin directions are the brackets with `p`. They are also the brackets with the
vector of the mean spins, and the conservation of the ordered pairs then bounds their second moments linearly in time.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open scoped Matrix.Norms.L2Operator Topology

variable {d N : ℕ} [NeZero d] {η : Bond d} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)} {k : Two d} {β : ℝ} {ψ : One d} {p v : Fin N → ℝ}

/-- For the ordered pairs in the direction `a` the means select the bracket of the mean vector with `a`. -/
theorem meanCharge_direction (hψ : Admissible η ψ) (a : Fin N → ℝ) : meanCharge η β ψ V.T (direction 𝔤 a) = V.act (lieBracket 𝔤 (meanVector η β ψ V) a) := by
  rw [meanCharge,Rep.act,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  change ∑ b, ((direction 𝔤 a (e,b):ℂ)*bulkMean η β ψ (V.T b))•V.T e = _
  rw [← Finset.sum_smul]
  congr 1
  rw [lieBracket]
  push_cast
  refine sum_congr rfl fun c _ => ?_
  rw [direction,← bulkMean_real (β:=β) hψ (V.herm c)]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [𝔤.f_cyc c b e]
  change _ = ((bulkMean η β ψ (V.T c)).re:ℂ)*_*_
  ring

theorem act_combination (a : Fin N → ℝ) (μ : Fin N → ℝ) : V.act (lieBracket 𝔤 μ a) = ∑ b, (a b:ℂ)•V.act (lieBracket 𝔤 μ (Pi.single b 1)) := by
  have h : lieBracket 𝔤 μ a = ∑ b, a b•lieBracket 𝔤 μ (Pi.single b 1) := by
    change lieAd 𝔤 μ a = ∑ b, a b•lieAd 𝔤 μ (Pi.single b 1)
    conv_lhs => rw [pi_eq_sum_univ' a]
    simp only [map_sum,map_smul]
  rw [h]
  induction (univ : Finset (Fin N)) using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,V.act_zero]
  | insert b s hb ih => rw [sum_insert hb,sum_insert hb,V.act_add,V.act_smul,ih]

theorem NearDerivative.zero (hψ : Admissible η ψ) : NearDerivative η β ψ 0 := by
  refine ⟨1,one_pos,fun k => Eventually.of_forall fun R n F _ _ => ⟨0,?_,?_⟩⟩
  · have h : η.jcur2 0 = 0 := by simpa using jcur2_smul η 0 (0:One d)
    have h' (x : ℤ) : placeAt (0 : Obs d 2) n x = 0 := by simpa using placeAt_smul (0:ℂ) (0 : Obs d 2) n x
    simp only [h,h',smul_zero,sum_const_zero,map_zero,sub_zero]
    rw [dev_zero (hψ.exponent β n)]
    positivity
  · rw [dev_zero (hψ.exponent β n)]
    positivity

/-- **Transverse spins spread at most diffusively.** The spin direction `v` is orthogonal to all directions that commute with the field. The ordered pairs of spins are conserved after a local correction. -/
theorem transverse_diffusive (he : η.h = toCfg k) (hi : Invariant V k) (ho : ∀ a, ∃ (w m : ℕ) (Z L R : Obs d w), EndConserved η V.T (fun p => 𝔤.f a p.1 p.2) Z L R m) (hv : V.act v ≠ 0)
    (ht : ∀ w, Commute (V.act w) (V.act p) → v ⬝ᵥ w = 0) (β : ℝ) : AtMostDiffusive η β (V.act p) (V.act v) := by
  classical
  have hψ := act_admissible he hi p
  have hV := trace_constant hv
  let μ := meanVector η β (V.act p) V
  obtain ⟨u,hu⟩ := lieAd_orthogonal (𝔤:=𝔤) (a:=p) (v:=v) fun w hw => ht w (by
    have h := act_bracket (V:=V) p w
    rw [hw,V.act_zero,smul_zero] at h
    exact (sub_eq_zero.mp h).symm)
  obtain ⟨a,ha⟩ : ∃ a, lieBracket 𝔤 μ a = v := lieAd_range (𝔤:=𝔤) (a:=μ) (a':=p) (fun w hw => (mean_centralizer he hi hV p β w).mp hw) ⟨u,hu⟩
  have hnear : NearDerivative η β (V.act p) (V.act v) := by
    rw [← ha,act_combination]
    refine Finset.sum_induction _ (NearDerivative η β (V.act p)) (fun _ _ => NearDerivative.add hψ) (NearDerivative.zero hψ) fun b _ => NearDerivative.smul hψ ?_ _
    obtain ⟨w,m,Z,L,R,h⟩ := ho b
    rw [← meanCharge_direction hψ,direction_single]
    exact (h.local_form fun i => invariant_conserves_basis he hi i).near_derivative hψ fun i => invariant_conserves_basis he hi i
  refine hnear.diffusive hψ (invariant_conserves he hi v) (V.act_herm v) (V.trace_act v) hv ?_
  have h₁ := bulkMean_space (β:=β) hψ (act_space (V:=V) v)
  have h₂ : μ ⬝ᵥ v = 0 := by
    have h₃ := lieBracket_skew (𝔤:=𝔤) μ μ a
    rwa [self_eq_neg.mp (lieBracket_anti μ μ),zero_dotProduct,zero_eq_neg,ha] at h₃
  rw [ntr_act_mul,h₂,Complex.ofReal_zero,zero_mul] at h₁
  exact (mul_eq_zero.mp h₁).resolve_left (Complex.ofReal_ne_zero.mpr hV)

/-- Transverse spins spread at most diffusively in the chain of a rational bond, in every field and at every temperature. -/
theorem rational_transverse {σ : ℝ} (he : η.h = toCfg k) (hi : Invariant V k) {y : Fin N → ℝ} (hy : y ≠ 0) (hr : Test V k σ (V.act y)) (hv : V.act v ≠ 0) (ht : ∀ w, Commute (V.act w) (V.act p) → v ⬝ᵥ w = 0) (β : ℝ) :
    AtMostDiffusive η β (V.act p) (V.act v) := by
  classical
  exact transverse_diffusive he hi (fun a => ⟨1,0,_,_,_,direction_single a ▸ rational_ends he hi hy hr (Pi.single a 1)⟩) hv ht β

end Kpz.ThermalOrder
