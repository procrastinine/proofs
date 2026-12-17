import Kpz.Yangian.SpinAlgebra

/-!
# Orthogonality of the two commuting spins

The scalar product of the two projected spin vectors commutes
with the spin. Projecting a second time shows that it vanishes
as an operator.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Rep G α} {B : Submodule ℂ (Matrix α α ℂ)}
    {P : Module.End ℂ (Matrix α α ℂ)}

namespace SpinAlgebra

variable (h : SpinAlgebra A B) (p : TraceProjection B P)

variable {Q : Module.End ℂ (Matrix α α ℂ)}

lemma intertwine (hc : Covariant A P) (a b : Fin N) :
    adM (A.T a) (P (A.T b)) = Complex.I • ∑ i, (G.f a b i : ℂ) • P (A.T i) := by
  have he : P (adM (A.T a) (A.T b)) = adM (A.T a) (P (A.T b)) :=
    LinearMap.congr_fun (hc a) (A.T b)
  rw [← he,ad_apply,A.comm,map_smul,map_sum]
  simp only [map_smul]

lemma contraction (hp : Covariant A P) (hq : Covariant A Q) :
    ∃ z : ℂ, ∑ i, P (A.T i) * Q (A.T i) = z • 1 := by
  apply A.irred
  intro a
  symm
  rw [← sub_eq_zero,← ad_apply,map_sum]
  simp only [ad_mul,intertwine hp,intertwine hq,smul_mul_assoc,mul_smul_comm,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_add_distrib]
  rw [← Finset.smul_sum,← Finset.smul_sum,← smul_add]
  apply smul_eq_zero_of_right
  rw [sum_comm,← Finset.sum_add_distrib]
  refine sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_eq_zero fun c _ => ?_
  rw [G.f_anti23 a c b,Complex.ofReal_neg,neg_smul,neg_add_cancel]

include h p

lemma complementary : Covariant A (LinearMap.id - P) := by
  intro i
  ext X : 1
  change adM (A.T i) X - P (adM (A.T i) X) = adM (A.T i) (X - P X)
  rw [map_sub]
  exact congrArg (_ - ·) (LinearMap.congr_fun (h.covariant p i) X)

lemma zero_projection (X : Matrix α α ℂ) : P (X - P X) = 0 := by
  rw [map_sub,p.fix h.star (p.mem _),sub_self]

lemma orthogonal :
    ∑ i, P (A.T i) * (A.T i - P (A.T i)) = 0 := by
  obtain ⟨z,hz⟩ := contraction (h.covariant p) (h.complementary p)
  change ∑ i, P (A.T i) * (A.T i - P (A.T i)) = z • 1 at hz
  have he : z • (1 : Matrix α α ℂ) ∈ B := B.smul_mem z h.one
  rw [hz,← p.fix h.star he,← hz,map_sum]
  exact sum_eq_zero fun i _ => by rw [h.left p (p.mem _),h.zero_projection p,mul_zero]

end SpinAlgebra
end Kpz.Yangian
