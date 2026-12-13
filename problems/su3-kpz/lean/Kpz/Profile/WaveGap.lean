import Kpz.Profile.WaveCasimir

/-!
# The positive Casimir gap

The brackets control the antisymmetric part of the second commutators.
Their squared norms sum to the adjoint Casimir times the energy of the
first commutators. Every nonzero Casimir eigenvalue is therefore at least
one quarter of the adjoint Casimir.
-/
noncomputable section
open Matrix
open scoped Kronecker ComplexConjugate
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}

lemma bracket_isometry (g : LieAlg N) (J : Fin N → Matrix α α ℂ) :
    ∑ a, ∑ b, hn (∑ e, (g.f a b e : ℂ) • J e)^2 =
      g.Cadj * ∑ e, hn (J e)^2 := by
  let H (a b e k : Fin N) := g.f a b e * g.f a b k * pair (J e) (J k)
  have he (a b : Fin N) :
      hn (∑ e, (g.f a b e : ℂ) • J e)^2 = ∑ e, ∑ k, H a b e k := by
    rw [← pair_self,pair_sum_left]
    simp only [pair_sum,pair_smul_left,pair_smul,H,mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have ho (e k : Fin N) : ∑ a, ∑ b, H a b e k =
      (if e = k then g.Cadj else 0) * pair (J e) (J k) := by
    rw [← g.casimir,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold H
    rw [g.f_anti23 a b e,g.f_anti23 a b k,neg_mul_neg]
  simp_rw [he]
  rw [sum3_rot (fun a b e => ∑ k, H a b e k),sum3_rot (fun b e a => ∑ k, H a b e k),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum3_rot (fun k a b => H a b e k)]
  simp only [ho,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,pair_self]

variable (A : Rep S.𝔤 α)

lemma bracket_energy (Y : Matrix α α ℂ) :
    ∑ a, ∑ b, hn (adM (A.T a * A.T b - A.T b * A.T a) Y) ^ 2 =
      S.𝔤.Cadj * ∑ e, hn (adM (A.T e) Y)^2 := by
  simp_rw [ad_comm_rep,hn_smul,Complex.norm_I,one_mul]
  exact bracket_isometry S.𝔤 (fun e => adM (A.T e) Y)

private lemma hn_sub_sq (X Y : Matrix α α ℂ) :
    hn (X-Y)^2 ≤ 2*hn X^2 + 2*hn Y^2 := by
  have h : hn (X-Y) ≤ hn X + hn Y := by rw [sub_eq_add_neg]; simpa only [hn_neg] using hn_add_le X (-Y)
  nlinarith only [pow_le_pow_left₀ (hn_nonneg _) h 2,sq_nonneg (hn X - hn Y)]

theorem eigenvalue_gap {Y : Matrix α α ℂ} {c : ℝ} (hy : hn Y = 1)
    (hc : A.cas Y = (c:ℂ) • Y) (hp : 0 < c) : S.𝔤.Cadj / 4 ≤ c := by
  have hb := bracket_energy A Y
  rw [energy A hc,hy,one_pow,mul_one] at hb
  have he := second_energy A hc
  rw [hy,one_pow,mul_one] at he
  have he' := (Finset.sum_comm.trans he)
  have hle : S.𝔤.Cadj*c ≤ 4*c^2 := by
    rw [← hb]
    calc
      _ ≤ ∑ a, ∑ b, (2*hn (adM (A.T a) (adM (A.T b) Y))^2 +
          2*hn (adM (A.T b) (adM (A.T a) Y))^2) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [← ad_bracket]
        exact hn_sub_sq _ _
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,he,he']
        ring
  exact le_of_mul_le_mul_right (by nlinarith) hp

end Kpz.Profile.Casimir
