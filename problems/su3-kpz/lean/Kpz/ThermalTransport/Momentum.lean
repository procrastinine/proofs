import Kpz.ThermalTransport.Representation
import Kpz.ThermalTransport.Evolution

/-!
# Thermal Hilbert spaces at fixed momentum

At every momentum the spatial Fourier transform of the static pairing
is positive semidefinite by finite Fourier sums. The null vectors now
include a translate minus the appropriate phase times the original
observable. The local commutator preserves them by symmetry and therefore
defines the Hamiltonian on the completed momentum space.
-/

noncomputable section

open Kpz.Setting MeasureTheory Real
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

theorem translate_add (x y : ℤ) (v : Loc d) :
    translate x (translate y v) = translate (x+y) v := Subtype.ext (Sh_add x y _)

theorem translate_zero (v : Loc d) : translate 0 v = v := Subtype.ext (Sh_zero _)

theorem translate_commutator (x : ℤ) (η : Bond d) (v : Loc d) :
    η.Kloc (translate x v) = translate x (η.Kloc v) := Subtype.ext (η.Kfun_Sh_loc v.2 x)

namespace GibbsLimit

variable {f : Yangian.One d} (G : GibbsLimit η β f)

/-- Static momentum pairing with the full unnormalized Gibbs covariance. -/
def pairing (k : ℝ) (v w : Loc d) :=
  ∑' m : ℤ, ph k m * G.Q v (translate m w)

theorem embed_local (v : Loc d) : G.form.embed v ∈ G.equilibrium.core := ⟨v,rfl⟩

theorem pairing_eq (k : ℝ) (v w : Loc d) :
    G.pairing k v w = G.equilibrium.phi (G.form.embed v) (G.form.embed w) k 0 := by
  unfold Equilibrium.phi
  simp_rw [G.equilibrium.time_zero]
  change _ = ∑' m : ℤ, ph k m * ⟪G.form.embed v,G.form.T m (G.form.embed w)⟫_ℂ
  simp only [G.form.T_embed,G.inner_embed,pairing]

theorem pairing_summable (k : ℝ) (v w : Loc d) :
    Summable fun m : ℤ => ph k m * G.Q v (translate m w) := by
  have h := G.equilibrium.summable_phi (G.embed_local v) (G.embed_local w) k 0
  simp_rw [G.equilibrium.time_zero] at h
  change Summable (fun m : ℤ => ph k m * ⟪G.form.embed v,G.form.T m (G.form.embed w)⟫_ℂ) at h
  simpa only [G.form.T_embed,G.inner_embed] using h

theorem pairing_nonneg (k : ℝ) (v : Loc d) : 0 ≤ (G.pairing k v v).re := by
  rw [G.pairing_eq,← G.equilibrium.transform (G.embed_local v),charFun_zero,Complex.ofReal_re]
  exact measureReal_nonneg

theorem pairing_conj (k : ℝ) (v w : Loc d) :
    conj (G.pairing k v w) = G.pairing k w v := by
  unfold pairing
  rw [Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq (fun m => ph k m * G.Q w (translate m v))]
  refine tsum_congr fun m => ?_
  have h := G.invariant m w (translate (-m) v)
  rw [translate_add,add_neg_cancel,translate_zero] at h
  rw [map_mul,G.hermitian,h,← ph_neg]
  rfl

theorem pairing_growth (k : ℝ) (v : Loc d) {r : ℕ} (hr : Supported v r) :
    ‖G.pairing k v v‖ ≤
      G.C^2 * G.B^(r+r) * ‖v‖ * ‖v‖ * ∑' m : ℤ, exp (-(G.rate * |(m:ℝ)|)) := by
  unfold pairing
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (G.pairing_summable k v v).norm).trans
    ((G.pairing_summable k v v).norm.tsum_le_tsum (fun m => ?_)
      ((summable_exp_neg_mul_abs G.decay).mul_left _))
  rw [norm_mul,norm_ph,one_mul]
  exact G.cluster v v r r hr hr m

/-- The exponential upper bound on the momentum norm is uniform in
momentum. Its growth rate in support is the same as for the Gibbs norm. -/
def momentum (k : ℝ) : InvariantForm η where
  Q := G.pairing k
  hermitian := G.pairing_conj k
  add v w u := by
    unfold pairing
    rw [← (G.pairing_summable k v u).tsum_add (G.pairing_summable k w u)]
    exact tsum_congr fun m => by rw [G.add,mul_add]
  smul z v w := by
    unfold pairing
    rw [← tsum_mul_left]
    exact tsum_congr fun m => by rw [G.smul]; ring
  nonneg := G.pairing_nonneg k
  invariant x v w := by
    refine tsum_congr fun m => ?_
    rw [translate_add,add_comm m x,← translate_add,G.invariant]
  symmetric v w := by
    refine tsum_congr fun m => ?_
    rw [G.symmetric,translate_commutator]
  C := G.C * (1 + ∑' m : ℤ, exp (-(G.rate * |(m:ℝ)|)))
  B := G.B
  coefficient := one_le_mul_of_one_le_of_one_le G.coefficient
    (le_add_of_nonneg_right (tsum_nonneg fun _ => (exp_pos _).le))
  growth := G.growth
  diagonal v r hv := by
    let z := ∑' m : ℤ, exp (-(G.rate * |(m:ℝ)|))
    have hz : 0 ≤ z := tsum_nonneg fun _ => (exp_pos _).le
    have hB := G.B_pos
    refine (G.pairing_growth k v hv).trans ?_
    calc
      _ ≤ G.C^2 * G.B^(r+r) * ‖v‖ * ‖v‖ * (1+z)^2 :=
        mul_le_mul_of_nonneg_left (show z ≤ (1+z)^2 by nlinarith) (by positivity)
      _ = _ := by change _ = (G.C*(1+z))^2 * _ * _ * _; ring

theorem momentum_inner (k : ℝ) (v w : Loc d) :
    ⟪(G.momentum k).embed v,(G.momentum k).embed w⟫_ℂ =
      G.equilibrium.phi (G.form.embed v) (G.form.embed w) k 0 := by
  rw [InvariantForm.inner_embed]
  exact G.pairing_eq k v w

end GibbsLimit
end Kpz.ThermalTransport
