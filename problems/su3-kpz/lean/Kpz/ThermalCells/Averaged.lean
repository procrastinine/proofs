import Kpz.ThermalCells.Fourier

/-!
# Correlations per site

Each physical observable is represented by its m translates in
a cell, divided by the square root of m. This normalization gives
an average over origins. At zero momentum one may shift any
component of an observable by a full cell.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {m : ℕ} [NeZero m]

open Offset Kpz.Setting
open scoped ComplexConjugate

def weight (m : ℕ) : ℂ := (Real.sqrt m : ℂ)⁻¹

lemma weight_square (m : ℕ) : conj (weight m) * weight m = (m:ℂ)⁻¹ := by
  simp only [weight,map_inv₀,Complex.conj_ofReal,← sq,inv_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

def averaged (a : Fin m → H) : Fibres m H := WithLp.toLp 2 fun i => weight m • a i

omit [NeZero m] [CompleteSpace H] in
lemma averaged_apply (a : Fin m → H) (i : Fin m) :
    averaged a i = weight m • a i := rfl

theorem averaged_mem {a : Fin m → H} (ha : ∀ i, a i ∈ E.core) :
    averaged a ∈ (E.induced m).core :=
  (E.induced_mem _).mpr fun i => E.core.smul_mem _ (ha i)

lemma phi_normalize (a b : H) (m : ℕ) (k t : ℝ) :
    E.phi (weight m • a) (weight m • b) k t = E.phi a b k t / m := by
  rw [div_eq_inv_mul,phi,phi,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,← weight_square]
  ring

theorem averaged_pair (a b : Fin m → H) (x : ℤ) (t : ℝ) :
    ⟪averaged a,(E.induced m).T x ((E.induced m).U t (averaged b))⟫_ℂ =
      (∑ i, ⟪a i,E.T (carry i x) (E.U t (b (slot i x)))⟫_ℂ) / m := by
  rw [E.induced_pair,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [averaged_apply,averaged_apply,map_smul,map_smul,inner_smul_left,inner_smul_right,
    ← mul_assoc,weight_square,div_eq_inv_mul]

theorem averaged_zero {a b : Fin m → H} (ha : ∀ i, a i ∈ E.core)
    (hb : ∀ i, b i ∈ E.core) (t : ℝ) :
    (E.induced m).phi (averaged a) (averaged b) 0 t =
      E.phi (∑ i, a i) (∑ j, b j) 0 t / m := by
  rw [E.induced_zero (E.averaged_mem ha) (E.averaged_mem hb)]
  simp only [averaged_apply,← Finset.smul_sum,phi_normalize]

lemma static_sum {a : H} (ha : a ∈ E.core) :
    (∑' x, (⟪a,E.T x a⟫_ℂ).re) = (E.phi a a 0 0).re := by
  rw [phi,Complex.re_tsum (E.summable_phi ha ha 0 0)]
  simp [Kpz.Setting.ph,E.time_zero]

lemma phi_add_left {a b c : H} (ha : a ∈ E.core) (hb : b ∈ E.core) (hc : c ∈ E.core)
    (k t : ℝ) : E.phi (a+b) c k t = E.phi a c k t + E.phi b c k t := by
  simp only [phi,inner_add_left,mul_add]
  exact (E.summable_phi ha hc k t).tsum_add (E.summable_phi hb hc k t)

lemma phi_add_right {a b c : H} (ha : a ∈ E.core) (hb : b ∈ E.core) (hc : c ∈ E.core)
    (k t : ℝ) : E.phi c (a+b) k t = E.phi c a k t + E.phi c b k t := by
  simp only [phi,map_add,inner_add_right,mul_add]
  exact (E.summable_phi hc ha k t).tsum_add (E.summable_phi hc hb k t)

lemma phi_zero_translate {a b : H} (ha : a ∈ E.core) (hb : b ∈ E.core) (x : ℤ) (t : ℝ) :
    E.phi (E.T x a+b) (E.T x a+b) 0 t = E.phi (a+b) (a+b) 0 t := by
  have ht := E.shift x a ha
  rw [E.phi_add_left ht hb (E.core.add_mem ht hb),
    E.phi_add_left ha hb (E.core.add_mem ha hb),E.phi_T_left,
    E.phi_add_right ht hb ha,E.phi_add_right ht hb hb,E.phi_add_right ha hb ha,
    E.phi_add_right ha hb hb,E.phi_T_right,E.phi_T_right]
  simp [Kpz.Setting.ph]

end Kpz.ThermalTransport.Equilibrium
