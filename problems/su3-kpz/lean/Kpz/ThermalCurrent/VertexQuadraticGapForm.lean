import Kpz.ThermalCurrent.VertexQuadraticGradient

/-!
# Symmetrization of the auxiliary current

Antisymmetry of the Lie bracket cancels the rapidity term when
exchanging the two vector indices. The difference between the full
and symmetrized squared norms is controlled by the commutator of two
vector generators. This avoids choosing any irreducible summands in
the space of equivariant matrices.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

def Vector (M : Fin N → Mat α) : Prop :=
  ∀ a b, adM (P.T a) (M b) = Complex.I • ∑ c, (G.f a b c : ℂ) • M c

def moment (u : ℝ) (a : Fin N) := (u:ℂ) • P.T a - P.J a

variable {P} (hm : P.Vector M)

include hm in
lemma Vector.skew (a b : Fin N) : adM (P.T a) (M b) + adM (P.T b) (M a) = 0 := by
  simp [hm a b,hm b a,fun c => G.f_anti a b c]

include hm in
lemma Vector.eigen (b : Fin N) : laplace P.T (M b) = (G.Cadj:ℂ) • M b := by
  unfold laplace
  simp only [hm _ _,map_smul,map_sum,Finset.smul_sum,smul_smul]
  have he (a c e : Fin N) :
      Complex.I * (G.f a b c:ℂ) * (Complex.I * G.f a c e) = ↑(G.f a b c * G.f a e c) := by
    rw [G.f_anti23 a c e,Complex.ofReal_mul,Complex.ofReal_neg]
    linear_combination (-(G.f a b c:ℂ) * G.f a e c) * Complex.I_mul_I
  simp_rw [he]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,← Complex.ofReal_sum,G.casimir,apply_ite Complex.ofReal,
    Complex.ofReal_zero,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

include hm in
lemma Vector.gradient (b : Fin N) :
    Casimir.energy P.T (M b) = G.Cadj * hn (M b)^2 :=
  eigen_energy P.hermT (hm.eigen b)

variable (P)

theorem jacobi_product (a b : Fin N) (X Y : Mat α) :
    ip (adM (P.J a) X) (adM (P.J b) Y) =
      ip (adM (P.J b) X) (adM (P.J a) Y) +
      ip X (adM (adM (P.J a) (P.J b)) Y) := by
  have he : adM (adM (P.J a) (P.J b)) Y =
      adM (P.J a) (adM (P.J b) Y) - adM (P.J b) (adM (P.J a) Y) := by
    simp only [ad_apply]
    noncomm_ring
  rw [ip_ad (P.hermJ a),ip_ad (P.hermJ b),he,ip_sub']
  ring

private lemma symmetric_pair {X Y A B : Mat α} (he : X+Y = -(A+B)) :
    hn X^2 + hn Y^2 + 2*ip X Y ≤ 2*hn A^2 + 2*hn B^2 := by
  have h : hn X^2 + hn Y^2 + 2*ip X Y = hn (X+Y)^2 := by
    rw [← ip_self (X+Y),ip_add,ip_comm X (X+Y),ip_add,ip_self,ip_comm Y X,
      ip_comm Y (X+Y),ip_add,ip_self]
    ring
  rw [h,he,hn_neg]
  exact hn_add_square _ _

private lemma symmetric_sum (X A : Fin N → Fin N → Mat α)
    (he : ∀ b a, X b a + X a b = -(A b a + A a b)) :
    (∑ b, ∑ a, hn (X b a)^2) + (∑ b, ∑ a, ip (X b a) (X a b)) ≤
      2 * ∑ b, ∑ a, hn (A b a)^2 := by
  have h := sum_le_sum (s:=univ) fun b _ =>
    sum_le_sum (s:=univ) fun a _ => symmetric_pair (he b a)
  simp only [sum_add_distrib,← Finset.mul_sum] at h
  have e (B : Fin N → Fin N → Mat α) :
      (∑ b, ∑ a, hn (B a b)^2) = ∑ b, ∑ a, hn (B b a)^2 := Finset.sum_comm
  rw [e X,e A] at h
  linarith

variable {P}

include hm in
theorem Vector.symmetric (u : ℝ) :
    (∑ b, Casimir.energy P.J (M b)) +
      (∑ b, ∑ a, ip (adM (P.J a) (M b)) (adM (P.J b) (M a))) ≤
      2 * ∑ b, Casimir.energy (P.moment u) (M b) := by
  refine symmetric_sum (fun b a => adM (P.J a) (M b))
    (fun b a => adM (P.moment u a) (M b)) ?_
  intro b a
  have he := hm.skew a b
  simp only [moment,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    at he ⊢
  linear_combination (norm := module) (u:ℂ) • he

include hm in
theorem Vector.compare (u : ℝ) :
    u^2 * G.Cadj * (∑ b, hn (M b)^2) ≤
      2 * (∑ b, Casimir.energy (P.moment u) (M b)) + 2 * ∑ b, Casimir.energy P.J (M b) := by
  rw [mul_assoc,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← hm.gradient]
  simp only [Casimir.energy,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have he : (u:ℂ) • adM (P.T a) (M b) = adM (P.moment u a) (M b) + adM (P.J a) (M b) := by
    simp only [moment,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    module
  rw [← sq_abs u,← mul_pow,← Real.norm_eq_abs,← Complex.norm_real,← hn_smul,he]
  exact hn_add_square _ _

end Quadratic
end Kpz.ThermalCurrent
