import Kpz.YangianRange.CrossingPencil
import Kpz.Yangian.PolynomialGate
import Kpz.Yangian.Rigidity

/-!
# The regular germ at infinite rapidity

After clearing scalar denominators, take the first nonzero coefficient
of the polynomial matrix at infinity. The intertwining equation makes
this coefficient commute with the spin on the first factor. Simultaneous
invariance then forces it to be scalar. Its removal gives a holomorphic
gate equal to the identity at the origin in inverse rapidity.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => auxHom (Fin d) ι
local notation "P" => siteHom (Fin d) ι
local notation "Jt" => PairM (Fin d) ι

theorem limit_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z = g z) : f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) he

lemma reciprocal (p : Polynomial ℂ) :
    MeromorphicAt (fun z : ℂ => p.eval z⁻¹) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using! hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact (MeromorphicAt.const a _).mul (((MeromorphicAt.id _).inv).pow n)

lemma numerator {M : ℂ → Mat ι} (hm : PolyMatrix M) :
    MeromorphicAt (fun z : ℂ => M z⁻¹) 0 := by
  have he : (fun z : ℂ => M z⁻¹) =
      fun z : ℂ => ∑ a, ∑ b, M z⁻¹ a b • Matrix.single a b (1 : ℂ) := by
    funext z
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  refine MeromorphicAt.fun_sum fun a _ => MeromorphicAt.fun_sum fun b _ => ?_
  obtain ⟨p,hp⟩ := hm a b
  simp only [hp]
  exact (reciprocal p).smul (MeromorphicAt.const _ _)

lemma real_axis :
    Tendsto (fun t : ℝ => ((t:ℂ)⁻¹)) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [← Complex.ofReal_inv,Complex.ofReal_zero] using!
      (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')

lemma principal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : ℂ → E}
    (h : MeromorphicAt M 0) (hn : ¬ ∀ᶠ z in 𝓝[≠] (0:ℂ), M z = 0) :
    ∃ g, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g z = c • M z := by
  obtain ⟨n,f,hf,he⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp h
  have hh : ¬ ∀ᶠ z in 𝓝 (0:ℂ), f z = 0 := by
    intro hz
    apply hn
    filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds hz] with z h₁ h₂
    rw [h₁,h₂,smul_zero]
  obtain ⟨m,g,hg,hz,hh⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hh
  refine ⟨g,hg,hz,?_⟩
  filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds hh,self_mem_nhdsWithin]
    with z h₁ h₂ h₃
  have hk := mul_ne_zero (zpow_ne_zero n (show z ≠ 0 from h₃)) (pow_ne_zero m (show z ≠ 0 from h₃))
  refine ⟨_,inv_ne_zero hk,?_⟩
  rw [h₁,h₂,sub_zero,smul_smul (z^n) (z^m),inv_smul_smul₀ hk]


variable [NeZero d] (Q : RationalSquare V)

lemma lift_leading (l : LiftGate Q.R) :
    ∃ g, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g z = c • l.num z⁻¹ := by
  apply principal (M := fun z => l.num z⁻¹) (numerator l.poly)
  intro hh
  obtain ⟨x,hx⟩ := (real_axis.eventually hh).exists
  change l.num ((x:ℂ)⁻¹)⁻¹ = 0 at hx
  rw [inv_inv,l.clears] at hx
  have hu : Q.R x * (Q.R x)ᴴ = 1 := (Q.labels.unitary x).2
  rw [(smul_eq_zero_iff_right (l.safe _)).mp hx,Matrix.zero_mul] at hu
  exact zero_ne_one hu

def Conserves (V : Rep G (Fin d)) (M : Two d) : Prop :=
  ∀ a, Commute M (total (V.T a))

omit [NeZero d] in
lemma lift_identity (l : LiftGate Q.R) (u : ℂ) :
    Conserves V (l.num u) ∧ relation V V.T u (l.num u) := by
  constructor
  · intro a
    have h := PolyMatrix.const (total (V.T a))
    refine (l.poly.mul h).axis (h.mul l.poly) (fun x => ?_) u
    rw [l.clears,smul_mul_assoc,mul_smul_comm]
    exact congrArg (_ • ·) ((Q.labels.gate x).total a).eq
  intro a
  let D := auxHom (Fin d) (Fin d) (V.T a)
  let H := tilt V V.T a
  have h := (PolyMatrix.const D).smul PolyScalar.id
  have t : l.num u * (u • D + H) = (u • D - H) * l.num u := by
    refine (l.poly.mul (h.add (PolyMatrix.const H))).axis
      ((h.sub (PolyMatrix.const H)).mul l.poly) (fun x => ?_) u
    have e : GateAt V V (x - (0 : ℝ)) (Q.R x) := by
      rw [sub_zero]; exact Q.labels.gate x
    have ht := e.exchange a
    rw [Complex.ofReal_zero,zero_smul,add_zero] at ht
    rw [l.clears,smul_mul_assoc,mul_smul_comm]
    exact congrArg (_ • ·) ht
  rw [Matrix.mul_add,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc] at t
  rw [ad_apply,smul_sub]
  exact by linear_combination (norm := abel) -t

omit [NeZero d] in
lemma lift_scaled (l : LiftGate Q.R) (u c : ℂ) :
    Conserves V (c • l.num u) ∧ relation V V.T u (c • l.num u) := by
  obtain ⟨hi,ht⟩ := lift_identity Q l u
  refine ⟨fun a => (hi a).smul_left _,fun a => ?_⟩
  rw [map_smul,smul_comm u,ht,smul_add,smul_mul_assoc,mul_smul_comm]


omit [NeZero d] in
lemma regular_scalar {g : ℂ → Two d} (hg : ContinuousAt g 0)
    (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), Conserves V (g z) ∧ relation V V.T z⁻¹ (g z)) :
    ∃ c : ℂ, g 0 = c • 1 := by
  have hi : Invariant V (g 0) := by
    intro a
    exact limit_eq (hg.mul (continuousAt_const (y:=total (V.T a))))
      (continuousAt_const.mul hg) (he.mono fun z hz => (hz.1 a).eq)
  refine hi.scalar_of_left fun a => ?_
  let D := auxHom (Fin d) (Fin d) (V.T a)
  let H := tilt V V.T a
  have h : adM D (g 0) = (0:ℂ) • (g 0 * H + H * g 0) := by
    refine limit_eq ((adM D).continuous_of_finiteDimensional.continuousAt.comp hg)
      (continuousAt_id.smul ((hg.mul continuousAt_const).add (continuousAt_const.mul hg))) ?_
    filter_upwards [he,self_mem_nhdsWithin] with z hz hn
    change adM D (g z) = z • (g z * H + H * g z)
    rw [← hz.2 a,smul_inv_smul₀ (show z ≠ 0 from hn)]
  rw [zero_smul] at h
  exact ad_eq_zero (sub_eq_zero.mp h).symm

/-- Scalar normalization of the spectral gate in inverse rapidity. -/
structure Germ (Q : RationalSquare V) where
  R : ℂ → Two d
  regular : AnalyticAt ℂ R 0
  origin : R 0 = 1
  data : ∀ᶠ z in 𝓝[≠] (0:ℂ), Conserves V (R z) ∧ relation V V.T z⁻¹ (R z)
  axis : ∀ᶠ t : ℝ in atTop, ∃ c : ℂ, c ≠ 0 ∧ R (t:ℂ)⁻¹ = c • Q.R t

theorem germ : Nonempty (Germ Q) := by
  obtain ⟨l⟩ := Q.S.pair.lift_exists Q.labels.rational
  obtain ⟨g,hg,hn,ht⟩ := lift_leading Q l
  obtain ⟨c,hc⟩ := regular_scalar (V:=V) hg.continuousAt (ht.mono fun z hz => by
    obtain ⟨a,_,h⟩ := hz
    rw [h]; exact lift_scaled Q l _ _)
  have hp : c ≠ 0 := fun h => hn (hc.trans (by rw [h,zero_smul]))
  refine ⟨fun z => c⁻¹ • g z,analyticAt_const.fun_smul hg,
    by rw [hc,inv_smul_smul₀ hp],?_,?_⟩
  · filter_upwards [ht] with z hz
    obtain ⟨a,_,h⟩ := hz
    rw [h,smul_smul]
    exact lift_scaled Q l _ _
  filter_upwards [real_axis.eventually ht] with t h
  obtain ⟨a,ha,h⟩ := h
  refine ⟨_,mul_ne_zero (mul_ne_zero (inv_ne_zero hp) ha) (l.safe t),?_⟩
  rw [h,inv_inv,l.clears,smul_smul c⁻¹ a,smul_smul]
  rfl

end Kpz.Yangian.Range.Crossing
