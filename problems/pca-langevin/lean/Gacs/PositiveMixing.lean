import Gacs.FiniteMixing
import Gacs.Variation
import Gacs.ProductEntropy

/-!
# Uniform bounds for all starts on a finite lattice

The degree and one-site probability bounds are fixed independently of
the lattice size. The latter occurs only in the prefactor of the estimate.
-/

noncomputable section
namespace Gacs.Erasure.Incidence

open Finset Real

variable {I D A : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A]
  {σ : D → Equiv.Perm I} {P : (I → A) → I → A → ℝ} {ε r : ℝ}

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem Positive.atoms (H : Positive σ P ε) (hε : 0 < ε)
    {q : (I → A) → ℝ} (hn : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1)
    (y : I → A) : ε^Fintype.card I ≤ evolve P q y := by
  calc
    _ = ∑ x, q x * ε^Fintype.card I := by rw [← sum_mul,hq,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hn x)
      have hh := prod_le_prod₀ (s := (univ : Finset I)) (fun _ _ => hε.le)
        (fun i _ => H.lower x i (y i))
      simpa [Incidence.parallel] using hh

omit [Fintype D] [DecidableEq D] [DecidableEq A] in
theorem Positive.start (H : Positive σ P ε)
    {p : (I → A) → ℝ} (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (t : ℕ) :
    (∀ x, 0 ≤ (evolve P)^[t] p x) ∧ ∑ x, (evolve P)^[t] p x = 1 := by
  induction t with
  | zero => exact ⟨hn,hp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun y => sum_nonneg fun x _ => mul_nonneg (ih.1 x) (H.parallel.nonneg x y),
      (H.mass _).trans ih.2⟩

theorem Positive.tv [Nonempty I] (H : Positive σ P ε) (hε : 0 < ε)
    (hr : 0 ≤ r) (hr' : r < 1) (hε' : (Fintype.card D : ℝ)*r ≤ ε)
    {p q : (I → A) → ℝ} (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (hm : ∀ x, 0 ≤ q x) (hq : ∑ x, q x = 1)
    {z : A} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (T : Tensorizes q z a)
    (fix : evolve P q = q) (n : ℕ) :
    variation ((evolve P)^[n] p) q ^ 2 ≤
      (1-a*r^Fintype.card D)^n * (Fintype.card I * (-log ε)) := by
  have hl (x : I → A) : ε^Fintype.card I ≤ q x := by
    simpa [fix] using H.atoms hε hm hq x
  have hd : 0 < ε^Fintype.card I := by positivity
  have hv (v : (I → A) → ℝ) (h : ∀ x, 0 ≤ v x) : Valid v q :=
    ⟨h,hm,fun x e => ((hd.trans_le (hl x)).ne' e).elim⟩
  have hu := H.start hn hp n
  refine (variation_sq (hv _ hu.1) hu.2 hq).trans
    ((H.decay hr hr' hε' (hv _ hn) hp hq ha ha' T fix n).trans ?_)
  have hb : 0 ≤ 1-a*r^Fintype.card D := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right ha' (pow_nonneg hr _)).trans
      (by rw [one_mul]; exact pow_le_one₀ hr hr'.le))
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb n)
  simpa [log_pow] using atom_bound hp hn hd hl

theorem Positive.product_tv [Nonempty I] (H : Positive σ P ε) (hε : 0 < ε)
    (hr : 0 ≤ r) (hr' : r < 1) (hε' : (Fintype.card D : ℝ)*r ≤ ε)
    {p : (I → A) → ℝ} (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    {w : I → A → ℝ} (hw : Stochastic w) (z : A)
    (fix : evolve P (productLaw w) = productLaw w) (n : ℕ) :
    variation ((evolve P)^[n] p) (productLaw w) ^ 2 ≤
      (1-r^Fintype.card D)^n * (Fintype.card I * (-log ε)) := by
  have hm (x : I → A) : 0 ≤ productLaw w x := prod_nonneg fun i _ => hw.nonneg i (x i)
  simpa only [one_mul] using H.tv hε hr hr' hε' hn hp hm (product_mass hw.total)
    zero_le_one le_rfl (product_tensorizes hw.total z) fix n

end Gacs.Erasure.Incidence
