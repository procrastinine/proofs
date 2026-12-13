module

public import Quench.Three.Characters.MomentLimit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Differentiating in aspect ratio and twist

Both the finite traces and the limiting series have the same
differentiation rule. Normal convergence of every differentiated
series is proved on each compact positive temperature interval.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

variable {b : Label → ℂ} {A B u y : ℝ}

def mixed (k m : ℕ) (F : ℝ → ℝ → ℂ) (u y : ℝ) :=
  iteratedDeriv k (fun v => iteratedDeriv m (F v) y) u

theorem mixed_moments (G : ℕ → ℕ → ℝ → ℝ → ℂ)
    (ha : ∀ k m u y, 0 < y → HasDerivAt (fun v => G k m v y) (G (k+1) m u y) u)
    (hv : ∀ k m u y, 0 < y → HasDerivAt (G k m u) (G k (m+1) u y) y)
    (k m : ℕ) (u : ℝ) (hy : 0 < y) :
    mixed k m (G 0 0) u y = G k m u y := by
  have he (m : ℕ) (v y : ℝ) (h : 0 < y) : iteratedDeriv m (G 0 0 v) y = G 0 m v y := by
    induction m generalizing y with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ]
      have hw : iteratedDeriv m (G 0 0 v) =ᶠ[𝓝 y] G 0 m v :=
        (lt_mem_nhds h : ∀ᶠ z : ℝ in 𝓝 y, 0 < z).mono fun z hz => ih z hz
      exact hw.deriv_eq.trans (hv 0 m v y h).deriv
  have hh (k : ℕ) (v : ℝ) : iteratedDeriv k (fun x => G 0 m x y) v = G k m v y := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ,show iteratedDeriv k (fun x => G 0 m x y) =
        (fun x => G k m x y) from funext ih]
      exact (ha k m v y hy).deriv
  rw [mixed,show (fun v => iteratedDeriv m (G 0 0 v) y) = (fun v => G 0 m v y) from
    funext (fun v => he m v y hy)]
  exact hh _ _

theorem ring_mixed (R : RowSpectrum Colour n) (c : (Fin n → Colour) → ℂ)
    (k m : ℕ) (u : ℝ) (hy : 0 < y) :
    mixed k m (ringMoment R c 0 0) u y = ringMoment R c k m u y := by
  apply mixed_moments (ringMoment R c) _ _ _ _ _ hy
  · intro k m u y _
    exact HasDerivAt.fun_sum fun j _ => (moment_angular k m u y _ _).const_mul (c j)
  intro k m u y _
  exact HasDerivAt.fun_sum fun j _ => (moment_vertical k m u y _ _).const_mul (c j)

def majorant (d : ℕ) (A B : ℝ) (a : Label) :=
  count a * Real.exp (-(A/2)*a.rate) * momentCost d A B

theorem majorant_sum (d : ℕ) (hA : 0 < A) (B : ℝ) : Summable (majorant d A B) :=
  (count_summable (half_pos hA)).mul_right _

theorem majorant_bound (hb : ∀ a, ‖b a‖ ≤ 1) (k m : ℕ) (u : ℝ) (hA : 0 < A)
    (hy : y ∈ Set.Icc A B) (a : Label) :
    ‖levelMoment b k m u y a‖ ≤ majorant (k+m) A B a := by
  rw [levelMoment,norm_mul,norm_mul,Complex.norm_natCast,majorant,mul_assoc,mul_comm
    (Real.exp _)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (hb a)).trans
    (moment_dominated _ _ _ hA hy a.cone)) (Nat.cast_nonneg _)

theorem summable_moments (hb : ∀ a, ‖b a‖ ≤ 1) (k m : ℕ) (u : ℝ) (hy : 0 < y) :
    Summable (levelMoment b k m u y) :=
  (majorant_sum (k+m) hy y).of_norm_bounded (majorant_bound hb k m u hy ⟨le_rfl,le_rfl⟩)

theorem series_mixed (hb : ∀ a, ‖b a‖ ≤ 1) (k m : ℕ) (u : ℝ) (hy : 0 < y) :
    mixed k m (seriesMoment b 0 0) u y = seriesMoment b k m u y := by
  apply mixed_moments (seriesMoment b) _ _ _ _ _ hy
  · intro k m u y hy
    refine hasDerivAt_tsum (g := fun a v => levelMoment b k m v y a)
      (g' := fun a v => levelMoment b (k+1) m v y a)
      (majorant_sum (k+1+m) hy y) ?_ ?_ (summable_moments hb k m u hy) u
    · exact fun a v => ((moment_angular k m v y _ _).const_mul (b a)).const_mul (count a:ℂ)
    exact fun a v => majorant_bound hb _ _ v hy ⟨le_rfl,le_rfl⟩ a
  intro k m u y hy
  have he : y ∈ Set.Ioo (y/2) (y+1) := ⟨half_lt_self hy,lt_add_one _⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := fun a v => levelMoment b k m u v a)
    (g' := fun a v => levelMoment b k (m+1) u v a)
    (majorant_sum (k+(m+1)) (half_pos hy) (y+1)) isOpen_Ioo isPreconnected_Ioo ?_ ?_ he
    (summable_moments hb k m u hy) he
  · exact fun a v _ => ((moment_vertical k m u v _ _).const_mul (b a)).const_mul (count a:ℂ)
  exact fun a _ hv => majorant_bound hb _ _ u (half_pos hy) (Set.Ioo_subset_Icc_self hv) a

theorem Resolved.mixed_limit [l.NeBot] {c : ∀ i, (Fin (N i) → Colour) → ℂ}
    (h : Resolved (l := l) S c b) (hn : Tendsto N l atTop) {U Y : ι → ℝ}
    (hu : Tendsto U l (𝓝 u)) (hy : Tendsto Y l (𝓝 y)) (hp : 0 < y) (k m : ℕ) :
    Tendsto (fun i => mixed k m (ringMoment (S i) (c i) 0 0) (U i) (Y i)) l
      (𝓝 (mixed k m (seriesMoment b 0 0) u y)) := by
  rw [series_mixed h.2.1 _ _ _ hp]
  refine (h.moment hn hu hy hp k m).congr' ?_
  filter_upwards [hy.eventually (lt_mem_nhds hp)] with i hi
  rw [ring_mixed _ _ _ _ _ hi]

end Quench.Potts.Three.Modular
end
