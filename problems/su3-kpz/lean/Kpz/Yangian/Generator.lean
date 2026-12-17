import Kpz.Yangian.Labels

/-!
# The interaction recovered by differentiating the scattering matrix

A root-normalized solution of the ratio equations determines real
energy labels. Along an edge with coupling gap d their difference
is 4/d. No acyclicity is used here, so this also treats graphs with
cycles on which the phase ratios are consistent.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian

theorem RealAxisRational.differentiable {r : ℝ → ℂ} (hr : RealAxisRational r) :
    Differentiable ℝ r := by
  obtain ⟨P,Q,hQ,hr⟩ := hr
  rw [funext hr]
  have hp : Differentiable ℝ (fun u : ℝ => P.eval (u : ℂ)) :=
    fun u => (P.hasDerivAt (u : ℂ)).comp_ofReal.differentiableAt
  have hq : Differentiable ℝ (fun u : ℝ => Q.eval (u : ℂ)) :=
    fun u => (Q.hasDerivAt (u : ℂ)).comp_ofReal.differentiableAt
  exact hp.div hq hQ

variable {N : ℕ} {G : LieAlg N}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Rep G ι} {B : Rep G κ} {J : Type*} [Fintype J]

namespace PairSpectrum

/-- The normalized logarithmic derivative at zero, before proving reality. -/
def energy (z : ℝ → J → ℂ) (j : J) : ℂ :=
  Complex.I * star (z 0 j) * deriv (fun u => z u j) 0

namespace Labels

variable [Nonempty ι] {S : PairSpectrum A B J} {root : J} {z : ℝ → J → ℂ}
  (h : S.Labels root z)

include h

theorem differentiable (j : J) : Differentiable ℝ (fun u => z u j) :=
  (h.rational j).differentiable

theorem op_hasDerivAt (u : ℝ) : HasDerivAt (fun s => S.op (z s))
    (S.op (fun j => deriv (fun s => z s j) u)) u := by
  apply HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j s => z s j • S.P j) (A' := fun j => deriv (fun s => z s j) u • S.P j)
  exact fun j _ => ((h.differentiable j u).hasDerivAt).smul_const (S.P j)

theorem op_differentiable : Differentiable ℝ (fun u => S.op (z u)) :=
  fun u => (h.op_hasDerivAt u).differentiableAt

omit [Nonempty ι] in
lemma opposite {j k : J} (he : S.graph.Adj j k) : z 0 j = - z 0 k := by
  rw [h.step he, phase_zero (sub_ne_zero.mpr (h.gaps he)), neg_one_mul]

omit [Nonempty ι] in
lemma energy_root : energy z root = 0 := by
  simp [energy, h.root_value]

lemma derivative_step {j k : J} (he : S.graph.Adj j k) :
    deriv (fun u => z u j) 0 =
      Complex.I * 4 / ((S.x j : ℂ) - S.x k) * z 0 k - deriv (fun u => z u k) 0 := by
  have hn := sub_ne_zero.mpr (h.gaps he)
  rw [show (fun u => z u j) = (fun u => phase (S.x j - S.x k) u * z u k)
      from funext (h.step he)]
  have hp := ((phase_deriv_zero hn).mul (h.differentiable k 0).hasDerivAt).deriv
  rw [phase_zero hn, neg_one_mul, Complex.ofReal_sub, ← sub_eq_add_neg] at hp
  exact hp

theorem energy_step {j k : J} (he : S.graph.Adj j k) :
    energy z j - energy z k = 4 / ((S.x j : ℂ) - S.x k) := by
  rw [energy, energy, h.derivative_step he, h.opposite he, star_neg]
  calc
    _ = -(Complex.I * Complex.I) * (star (z 0 k) * z 0 k) * (4 / ((S.x j : ℂ) - S.x k)) := by
      ring
    _ = _ := by rw [Complex.I_mul_I, h.unit, neg_neg, one_mul, one_mul]

theorem energy_real (j : J) : ((energy z j).re : ℂ) = energy z j := by
  apply along_graph (p := fun k => ((energy z k).re : ℂ) = energy z k)
    S.preconnected (root := root) _ _ j
  · simp [h.energy_root]
  · intro l k he hk
    have hm : energy z l = ((4 / (S.x l - S.x k) : ℝ) : ℂ) + energy z k := by
      rw [← sub_eq_iff_eq_add, h.energy_step he]
      push_cast
      rfl
    rw [hm, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add, hk]

theorem energy_diff {j k : J} (he : S.graph.Adj j k) :
    (energy z j).re - (energy z k).re = 4 / (S.x j - S.x k) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, h.energy_real, h.energy_real, h.energy_step he]
  push_cast
  rfl

theorem generator :
    Complex.I • ((S.op (z 0))ᴴ * deriv (fun u => S.op (z u)) 0) =
      S.op (fun j => ((energy z j).re : ℂ)) := by
  erw [S.op_star, (h.op_hasDerivAt 0).deriv, S.op_mul]
  simp only [h.energy_real]
  simp only [energy, op, smul_sum, smul_smul, mul_assoc]

end Labels

end PairSpectrum

end Kpz.Yangian
