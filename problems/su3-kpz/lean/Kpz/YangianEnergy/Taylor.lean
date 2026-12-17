import Kpz.YangianEnergy.Recursion

/-!
# Finite-order identities of smooth matrix paths

Equality of derivatives through order n is compatible with products,
linear maps and differentiation. A product can be cancelled on the
right if the constant coefficient is a unit, without constructing an
inverse path.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian.Periodic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f g p q : ℝ → Mat ι} {m n : ℕ}

abbrev Smooth (f : ℝ → Mat ι) := ContDiff ℝ ∞ f

lemma smooth_at (hf : Smooth f) (n : ℕ) (u : ℝ) : ContDiffAt ℝ (↑n : ℕ∞ω) f u :=
  (contDiff_infty.mp hf n).contDiffAt

lemma smooth_deriv (hf : Smooth f) : Smooth (deriv f) := by
  refine contDiff_infty.mpr fun n => ?_
  have h := contDiff_infty.mp hf (n+1)
  rw [Nat.cast_add, Nat.cast_one] at h
  exact h.deriv'

lemma smooth_linear (A : Mat ι →ₗ[ℝ] Mat κ) (hf : Smooth f) :
    Smooth (fun u => A (f u)) := A.toContinuousLinearMap.contDiff.comp hf

lemma iterated_linear (A : Mat ι →ₗ[ℝ] Mat κ) (hf : Smooth f) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun t => A (f t)) u = A (iteratedDeriv n f u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    have h := (hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) u).hasDerivAt
    exact (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u h).deriv

def adjointMap (ι : Type*) : Mat ι →ₗ[ℝ] Mat ι where
  toFun M := Mᴴ
  map_add' := conjTranspose_add
  map_smul' := by intros; simp [conjTranspose_smul]

lemma smooth_star (hf : Smooth f) : Smooth (fun t => (f t)ᴴ) :=
  smooth_linear (adjointMap _) hf

lemma iterated_star (hf : Smooth f) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun t => (f t)ᴴ) u = (iteratedDeriv n f u)ᴴ :=
  iterated_linear (adjointMap _) hf n u

/-- Contact through a specified order at the regular point. -/
def Same (n : ℕ) (f g : ℝ → Mat ι) : Prop :=
  ∀ k ≤ n, iteratedDeriv k f 0 = iteratedDeriv k g 0

namespace Same

lemma refl (f : ℝ → Mat ι) : Same n f f := fun _ _ => rfl
lemma of_eq (h : ∀ t, f t = g t) : Same n f g := fun _ _ => by rw [funext h]
lemma symm (h : Same n f g) : Same n g f := fun k hk => (h k hk).symm
lemma trans (h : Same n f g) (h' : Same n g p) : Same n f p :=
  fun k hk => (h k hk).trans (h' k hk)
lemma mono (h : Same n f g) (hm : m ≤ n) : Same m f g :=
  fun k hk => h k (hk.trans hm)
lemma eval (h : Same n f g) : f 0 = g 0 := by simpa using h 0 (Nat.zero_le n)
lemma zero (h : f 0 = g 0) : Same 0 f g := by
  intro k hk
  have : k = 0 := by omega
  simpa [this] using h

lemma diff (h : Same (n+1) f g) : Same n (deriv f) (deriv g) := by
  intro k hk
  have he := h (k+1) (by omega)
  rw [iteratedDeriv_succ', iteratedDeriv_succ'] at he
  exact he

lemma linear (h : Same n f g) (hf : Smooth f) (hg : Smooth g) (A : Mat ι →ₗ[ℝ] Mat κ) :
    Same n (fun u => A (f u)) (fun u => A (g u)) := by
  intro k hk
  rw [iterated_linear A hf, iterated_linear A hg, h k hk]

lemma sub (h : Same n f g) (h' : Same n p q) (hf : Smooth f) (hg : Smooth g)
    (hp : Smooth p) (hq : Smooth q) :
    Same n (fun t => f t - p t) (fun t => g t - q t) := by
  intro k hk
  rw [iteratedDeriv_fun_sub (smooth_at hf k _) (smooth_at hp k _),
    iteratedDeriv_fun_sub (smooth_at hg k _) (smooth_at hq k _), h k hk, h' k hk]

lemma add (h : Same n f g) (h' : Same n p q) (hf : Smooth f) (hg : Smooth g)
    (hp : Smooth p) (hq : Smooth q) :
    Same n (fun t => f t + p t) (fun t => g t + q t) := by
  intro k hk
  rw [iteratedDeriv_fun_add (smooth_at hf k _) (smooth_at hp k _),
    iteratedDeriv_fun_add (smooth_at hg k _) (smooth_at hq k _), h k hk, h' k hk]

variable [DecidableEq ι]

lemma mul (h : Same n f g) (h' : Same n p q) (hf : Smooth f) (hg : Smooth g)
    (hp : Smooth p) (hq : Smooth q) :
    Same n (fun t => f t * p t) (fun t => g t * q t) := by
  intro k hk
  rw [iteratedDeriv_fun_mul (smooth_at hf k _) (smooth_at hp k _),
    iteratedDeriv_fun_mul (smooth_at hg k _) (smooth_at hq k _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [h i (by omega), h' (k-i) (by omega)]

lemma right (h : Same n f g) (hf : Smooth f) (hg : Smooth g) (hp : Smooth p) :
    Same n (fun t => f t * p t) (fun t => g t * p t) :=
  h.mul (refl _) hf hg hp hp

lemma left (h : Same n f g) (hf : Smooth f) (hg : Smooth g) (hp : Smooth p) :
    Same n (fun t => p t * f t) (fun t => p t * g t) :=
  (refl _).mul h hp hp hf hg

theorem cancel_right (h : Same n (fun t => f t * p t) (fun t => g t * p t))
    (hf : Smooth f) (hg : Smooth g) (hp : Smooth p) (hu : IsUnit (p 0)) : Same n f g := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have he := h k hk
    rw [iteratedDeriv_fun_mul (smooth_at hf k _) (smooth_at hp k _),
      iteratedDeriv_fun_mul (smooth_at hg k _) (smooth_at hp k _),
      ← sum_erase_add _ _ (self_mem_range_succ k),
      ← sum_erase_add _ (fun i => (k.choose i : Mat ι) * iteratedDeriv i g 0 *
        iteratedDeriv (k-i) p 0) (self_mem_range_succ k)] at he
    have hh : ∑ i ∈ (range (k+1)).erase k, (k.choose i : Mat ι) * iteratedDeriv i f 0 *
          iteratedDeriv (k-i) p 0 =
         ∑ i ∈ (range (k+1)).erase k, (k.choose i : Mat ι) * iteratedDeriv i g 0 *
          iteratedDeriv (k-i) p 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have ⟨hne, hle⟩ := mem_erase.mp hi
      have := mem_range.mp hle
      rw [ih i (by omega) (by omega)]
    rw [hh] at he
    apply hu.mul_right_cancel
    simpa only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
      using add_left_cancel he

end Same

end Kpz.Yangian.Periodic
