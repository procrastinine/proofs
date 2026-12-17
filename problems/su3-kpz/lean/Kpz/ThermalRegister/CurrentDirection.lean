import Kpz.ThermalRegister.CurrentCubic

/-!
# Arbitrary real spin directions

The generators of a reducible register share a common nonnegative
variance by invariance of their trace pairing. The leading term of
the register response is linear in the spin direction, with the same
coefficient in every direction.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalCurrent.Quadratic

variable {s : ℕ} {h u t C : ℝ} (P : Quadratic V α s h)

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

def generator (v : Fin N → ℝ) : Mat α := ∑ a, (v a:ℂ) • P.T a

lemma generator_herm (v : Fin N → ℝ) : (generator P v)ᴴ = generator P v := by
  simp only [generator,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,P.hermT]

lemma real_form :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ a b, ntr (P.T a * P.T b) = if a=b then (v:ℂ) else 0 := by
  obtain ⟨z,hz⟩ := trace_form P
  by_cases ha : Nonempty (Fin N)
  · obtain ⟨a⟩ := ha
    have e := (hz a a).trans (ite_eq_left rfl)
    have h₀ := re_ntr_conjTranspose_mul_self_nonneg (P.T a)
    rw [P.hermT,e] at h₀
    have hr : star z = z := by
      rw [← e,← ntr_conjTranspose,conjTranspose_mul,P.hermT]
    exact ⟨z.re,h₀,by rw [Complex.conj_eq_iff_re.mp hr]; exact hz⟩
  · exact ⟨0,le_refl _,fun a => (ha ⟨a⟩).elim⟩

def variance := (real_form P).choose

lemma variance_nonneg : 0 ≤ variance P := (real_form P).choose_spec.1

lemma trace_orth (a b : Fin N) :
    ntr (P.T a * P.T b) = if a=b then (variance P:ℂ) else 0 := (real_form P).choose_spec.2 a b

lemma generator_sq (v : Fin N → ℝ) :
    normalizedHS (generator P v)^2 = variance P * ∑ a, (v a)^2 := by
  rw [normalizedHS_sq,generator_herm]
  change (ntr (generator P v * generator P v)).re = _
  simp only [generator,Finset.sum_mul,Finset.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    ntr_sum,ntr_smul,trace_orth,mul_ite,mul_zero,Finset.sum_ite_eq',
    mem_univ,ite_true,Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re]
  exact sum_congr rfl fun a _ => by ring

def multiplier (u : ℝ) : ℝ := G.Cadj * variance P / (2*u^3)

lemma ordered_act (V : Rep G (Fin d)) (v : Fin N → ℝ) (n : ℕ) :
    Kpz.Yangian.ordered V (V.act v) n = ∑ a, (v a:ℂ) • Kpz.Yangian.ordered V (V.T a) n := by
  simp only [Kpz.Yangian.ordered,Rep.act,map_sum,map_smul,loc_sum,loc_smul,Finset.sum_mul,
    Matrix.smul_mul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun a b =>
    ∑ y : Fin n, ∑ x ∈ Iio y,
      ((v a:ℂ) * -Complex.I) • (loc x (adM (V.T b) (V.T a)) * loc y (V.T b)))]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by rw [mul_comm]

lemma pair_sum {κ : Type} [Fintype κ] (F : κ → Index d → Index d → ℂ) (c : κ → ℂ)
    (E : Finset (Fin n)) :
    pairs (twoTerm (fun p q => ∑ a, c a * F a p q)) E =
      ∑ a, c a • pairs (twoTerm (F a)) E := by
  have ht (i j : Fin n) : twoTerm (fun p q => ∑ a, c a * F a p q) i j =
      ∑ a, c a • twoTerm (F a) i j := by
    simp only [twoTerm,oneTerm,Finset.sum_smul,Finset.mul_sum,Matrix.mul_smul,
      Finset.smul_sum,smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [pairs,ht,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem generator_coefficient (hs : 1 ≤ s) (u : ℝ) (v : Fin N → ℝ) (n : ℕ) :
    pairs (twoTerm (coefficient (leading P) (generator P v) ((s:ℝ)/u)))
      (univ : Finset (Fin n)) =
      (multiplier P u:ℂ) • Kpz.Yangian.ordered V (V.act v) n := by
  have he : coefficient (leading P) (generator P v) ((s:ℝ)/u) =
      fun p q => ∑ a, (v a:ℂ) * coefficient (leading P) (P.T a) ((s:ℝ)/u) p q := by
    funext p q
    simp only [coefficient,generator,Finset.mul_sum,Matrix.mul_smul,ntr_sum,ntr_smul]
  rw [he,pair_sum (fun a => coefficient (leading P) (P.T a) ((s:ℝ)/u)),ordered_act,
    Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ordered_coefficient (trace_orth P) hs,smul_comm,multiplier]
  push_cast
  rfl

end Kpz.ThermalRegister.Response

