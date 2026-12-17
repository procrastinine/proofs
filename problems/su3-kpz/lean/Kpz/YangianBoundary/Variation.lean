import Kpz.YangianBoundary.Asymptotic

/-!
# Variations of smooth families at large rapidity

All limits in this section refer to finite Taylor orders at zero.
They therefore commute with multiplication, differentiation and
bounded linear operations without any uniform analytic hypothesis
on the rapidity parameter.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficient at order u⁻², with a vanishing first-order term. -/
structure Variation (H : ℝ → ℝ → E) (f g : ℝ → E) : Prop where
  smooth : ∀ u, ContDiff ℝ ∞ (H u)
  base : ContDiff ℝ ∞ f
  coeff : ContDiff ℝ ∞ g
  limit : ∀ n : ℕ, Expansion (fun u => iteratedDeriv n (H u) 0)
    (iteratedDeriv n f 0) 0 (iteratedDeriv n g 0)

namespace Variation

variable {H J : ℝ → ℝ → E} {f g a b : ℝ → E}

lemma congr (h : Variation H f g) (e : ∀ u t, H u t = J u t)
    (ea : ∀ t, f t = a t) (eb : ∀ t, g t = b t) : Variation J a b := by
  rwa [← funext (fun u => funext (e u)),← funext ea,← funext eb]

lemma fixed (hf : ContDiff ℝ ∞ f) : Variation (fun _ => f) f (fun _ => 0) where
  smooth _ := hf
  base := hf
  coeff := contDiff_const
  limit n := by simpa using Expansion.const (iteratedDeriv n f 0)

lemma add (h : Variation H f g) (k : Variation J a b) :
    Variation (fun u t => H u t + J u t) (fun t => f t + a t) (fun t => g t + b t) where
  smooth u := (h.smooth u).add (k.smooth u)
  base := h.base.add k.base
  coeff := h.coeff.add k.coeff
  limit n := by
    have hl := (h.limit n).add (k.limit n)
    rw [add_zero] at hl
    have e (u : ℝ) := iteratedDeriv_fun_add
      (contDiff_infty.mp (h.smooth u) n).contDiffAt (contDiff_infty.mp (k.smooth u) n).contDiffAt
      (x := 0)
    simp only [e,iteratedDeriv_fun_add (contDiff_infty.mp h.base n).contDiffAt
      (contDiff_infty.mp k.base n).contDiffAt,iteratedDeriv_fun_add
      (contDiff_infty.mp h.coeff n).contDiffAt (contDiff_infty.mp k.coeff n).contDiffAt]
    exact hl

lemma sum {ι : Type*} (s : Finset ι) {H : ι → ℝ → ℝ → E} {f g : ι → ℝ → E}
    (h : ∀ i ∈ s, Variation (H i) (f i) (g i)) :
    Variation (fun u t => ∑ i ∈ s, H i u t)
      (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fixed contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma linear (L : E →L[ℝ] F) (hf : ContDiff ℝ ∞ f) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => L (f s)) t = L (iteratedDeriv n f t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      (hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
        t).hasDerivAt).deriv

lemma map (h : Variation H f g) (L : E →L[ℝ] F) :
    Variation (fun u t => L (H u t)) (fun t => L (f t)) (fun t => L (g t)) where
  smooth u := L.contDiff.comp (h.smooth u)
  base := L.contDiff.comp h.base
  coeff := L.contDiff.comp h.coeff
  limit n := by
    simp only [linear L h.base,linear L h.coeff,fun u => linear L (h.smooth u)]
    simpa only [map_zero] using (h.limit n).map L

lemma smooth_derivative (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  apply ContDiff.deriv'
  simpa using h

lemma diff (h : Variation H f g) :
    Variation (fun u => deriv (H u)) (deriv f) (deriv g) where
  smooth u := smooth_derivative (h.smooth u)
  base := smooth_derivative h.base
  coeff := smooth_derivative h.coeff
  limit n := by simpa only [iteratedDeriv_succ'] using h.limit (n+1)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {X Y : ℝ → ℝ → A} {p r q s : ℝ → A}

lemma product (h : Variation X p r) (k : Variation Y q s) :
    Variation (fun u t => X u t * Y u t) (fun t => p t * q t)
      (fun t => r t * q t + p t * s t) where
  smooth u := (h.smooth u).mul (k.smooth u)
  base := h.base.mul k.base
  coeff := (h.coeff.mul k.base).add (h.base.mul k.coeff)
  limit n := by
    have hf (a b : ℝ → A) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :=
      iteratedDeriv_fun_mul (contDiff_infty.mp ha n).contDiffAt
        (contDiff_infty.mp hb n).contDiffAt (x := 0)
    rw [iteratedDeriv_fun_add (contDiff_infty.mp (h.coeff.mul k.base) n).contDiffAt
      (contDiff_infty.mp (h.base.mul k.coeff) n).contDiffAt]
    simp only [hf _ _ h.base k.base,hf _ _ h.coeff k.base,hf _ _ h.base k.coeff,
      fun u => hf _ _ (h.smooth u) (k.smooth u),← Finset.sum_add_distrib]
    have e := fun i => (h.limit i).mul (k.limit (n-i))
    unfold Expansion
    simp only [← Finset.sum_sub_distrib, Finset.smul_sum,smul_zero,sub_zero]
    refine tendsto_finsetSum _ fun i _ => ?_
    have he := e i
    simp only [zero_mul,mul_zero,add_zero,Expansion,smul_zero,sub_zero] at he
    simpa only [smul_comm (M := ℕ), nsmul_eq_mul,mul_sub,mul_add,mul_assoc] using
      (he.const_smul (n.choose i))

end Variation
end Kpz.Yangian.BoundaryRow
