import Kpz.YangianEnergy.AffineFamily

/-!
# Repeated differentiation of finite Gibbs expectations

A polynomial in Gibbs means stays a polynomial in Gibbs means
after each directional derivative. Bounds on insertions may depend
polynomially on the volume, uniformly over directions in a unit ball.
This suffices to control every fixed derivative order.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Filter Topology
namespace Thermodynamic



namespace AffineFamily
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    (B : AffineFamily E ι)


def BoundedInsertion (A : ∀ n, E → Mat (ι n)) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ n in atTop,
    ∀ v : E, ‖v‖ ≤ 1 → ‖A n v‖ ≤ C*(n:ℝ)^k

inductive MeanPolynomial : (ℕ → E → E → ℝ) → Prop where
  | basic {A : ∀ n, E → Mat (ι n)} (ha : BoundedInsertion A) :
      MeanPolynomial (fun n v => B.mean n (A n v))
  | add {f g} (hf : MeanPolynomial f) (hg : MeanPolynomial g) :
      MeanPolynomial (fun n v x => f n v x + g n v x)
  | sub {f g} (hf : MeanPolynomial f) (hg : MeanPolynomial g) :
      MeanPolynomial (fun n v x => f n v x - g n v x)
  | mul {f g} (hf : MeanPolynomial f) (hg : MeanPolynomial g) :
      MeanPolynomial (fun n v x => f n v x * g n v x)

variable {B} {f g : ℕ → E → E → ℝ}

omit [FiniteDimensional ℝ E] [∀ n, Nonempty (ι n)] [NormedSpace ℝ E] in
lemma BoundedInsertion.mul {A Y : ∀ n, E → Mat (ι n)} (ha : BoundedInsertion A)
    (hy : BoundedInsertion Y) : BoundedInsertion (fun n v => A n v * Y n v) := by
  obtain ⟨C,hc,k,h⟩ := ha
  obtain ⟨D,hd,l,h'⟩ := hy
  refine ⟨C*D,by positivity,k+l,?_⟩
  filter_upwards [h,h'] with n hn hn' v hv
  exact (norm_mul_le ..).trans ((mul_le_mul (hn v hv) (hn' v hv) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring))

omit [FiniteDimensional ℝ E] [∀ n, Nonempty (ι n)] in
lemma field_bound (B : AffineFamily E ι) {d : E → E} {K : ℝ}
    (hK : 0 ≤ K) (hd : ∀ v : E, ‖v‖ ≤ 1 → ‖d v‖ ≤ K) :
    BoundedInsertion (fun n v => B.field n (d v)) := by
  obtain ⟨C,hc,h⟩ := B.cost
  refine ⟨C*K,by positivity,1,?_⟩
  filter_upwards [h] with n hn v hv
  exact (hn _).trans ((mul_le_mul_of_nonneg_left (hd v hv) (by positivity : 0 ≤ C*n)).trans_eq
    (by rw [pow_one]; ring))

namespace MeanPolynomial

lemma diff (h : B.MeanPolynomial f) (n : ℕ) (v : E) : Differentiable ℝ (f n v) := by
  induction h with
  | basic => exact B.mean_diff _ _
  | add _ _ ih ih' => exact ih.add ih'
  | sub _ _ ih ih' => exact ih.sub ih'
  | mul _ _ ih ih' => exact ih.mul ih'

lemma along (h : B.MeanPolynomial f) {d : E → E} {K : ℝ}
    (hK : 0 ≤ K) (hd : ∀ v : E, ‖v‖ ≤ 1 → ‖d v‖ ≤ K) :
    B.MeanPolynomial (fun n v x => fderiv ℝ (f n v) x (d v)) := by
  induction h with
  | @basic A hA =>
    simp_rw [mean_fderiv]
    have hs := B.field_bound hK hd
    exact ((basic hs).mul (basic hA)).sub (basic (hs.mul hA))
  | @add f g hf hg ih ih' =>
    have he (n : ℕ) (v x : E) :
        fderiv ℝ (fun y => f n v y + g n v y) x (d v) =
          fderiv ℝ (f n v) x (d v) + fderiv ℝ (g n v) x (d v) := by
      rw [fderiv_fun_add (hf.diff n v x) (hg.diff n v x)]
      rfl
    simp_rw [he]
    exact ih.add ih'
  | @sub f g hf hg ih ih' =>
    have he (n : ℕ) (v x : E) :
        fderiv ℝ (fun y => f n v y - g n v y) x (d v) =
          fderiv ℝ (f n v) x (d v) - fderiv ℝ (g n v) x (d v) := by
      rw [fderiv_fun_sub (hf.diff n v x) (hg.diff n v x)]
      rfl
    simp_rw [he]
    exact ih.sub ih'
  | @mul f g hf hg ih ih' =>
    have he (n : ℕ) (v x : E) :
        fderiv ℝ (fun y => f n v y * g n v y) x (d v) =
          f n v x * fderiv ℝ (g n v) x (d v) +
            g n v x * fderiv ℝ (f n v) x (d v) := by
      rw [fderiv_fun_mul (hf.diff n v x) (hg.diff n v x)]
      simp
    simp_rw [he]
    exact (hf.mul ih').add (hg.mul ih)

omit [FiniteDimensional ℝ E] in
theorem bound (h : B.MeanPolynomial f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ᶠ n in atTop,
      ∀ v : E, ‖v‖ ≤ 1 → ∀ x : E, |f n v x| ≤ C*(n:ℝ)^k := by
  induction h with
  | basic hA =>
    obtain ⟨C,hc,k,h⟩ := hA
    refine ⟨C,hc,k,?_⟩
    filter_upwards [h] with n hn v hv x
    exact (B.mean_norm _ _ _).trans (hn v hv)
  | sub _ _ ih ih' | add _ _ ih ih' =>
    obtain ⟨C,hc,k,h⟩ := ih
    obtain ⟨D,hd,l,h'⟩ := ih'
    refine ⟨C+D,by positivity,k+l,?_⟩
    filter_upwards [h,h',eventually_ge_atTop 1] with n hn hn' hp v hv x
    have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hp
    rw [add_mul]
    refine le_trans ?_ ((add_le_add (hn v hv x) (hn' v hv x)).trans ?_)
    · first | exact abs_sub _ _ | exact abs_add_le _ _
    gcongr <;> omega
  | mul _ _ ih ih' =>
    obtain ⟨C,hc,k,h⟩ := ih
    obtain ⟨D,hd,l,h'⟩ := ih'
    refine ⟨C*D,by positivity,k+l,?_⟩
    filter_upwards [h,h'] with n hn hn' v hv x
    rw [abs_mul,pow_add]
    exact (mul_le_mul (hn v hv x) (hn' v hv x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end MeanPolynomial
end AffineFamily
end Thermodynamic
end Kpz.Yangian
