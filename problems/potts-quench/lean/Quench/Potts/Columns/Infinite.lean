module

public import Quench.Potts.Columns.Summable

/-!
# Thermodynamic limit of each harmonic at a moving compatible momentum
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Spatial

open MeasureTheory Real Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {β F G : ℝ} {f g : C → ℝ} {n N j : ℕ}

variable {ι : Type*} {l : Filter ι} {N' : ι → ℕ} {P : ι → ℝ} {p : ℝ}

/-- Either the nonnegative half of the centred ring or the reflected
negative half. For even circumference the antipode is counted once. -/
theorem half_limit (hβ : 0 ≤ β) (e : ℝ) (hc : ∑ c, f c = 0)
    (hn : Tendsto N' l atTop) (hp : Tendsto P l (𝓝 p)) (k : ℤ) (d : ℕ) (hd : d ≤ 1) :
    Tendsto (fun i => ∑ j ∈ range ((N' i + 1 - d)/2),
      cos (P i * (j+d:ℕ)) * (timeMode e β f k (j+d) (N' i)).re) l
      (𝓝 (∑' j : ℕ, cos (p * (j+d:ℕ)) * (lineMode e β f k (j+d)).re)) := by
  obtain ⟨n,h₀,hs⟩ := ((eventually_gt_atTop 0).and (detect C hβ e one_pos)).exists
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun c => |f c|) univ_nonempty
  have hu := (summable_blocks (ratio_nonneg C hβ e h₀) hs h₀).mul_right (3*(|f a| * |f a|))
  let b (i : ι) (j : ℕ) := if j < (N' i + 1 - d)/2 then
    cos (P i * (j+d:ℕ)) * (timeMode e β f k (j+d) (N' i)).re else 0
  suffices h : Tendsto (fun i => ∑' j, b i j) l
      (𝓝 (∑' j : ℕ, cos (p * (j+d:ℕ)) * (lineMode e β f k (j+d)).re)) by
    refine h.congr fun i => ?_
    rw [tsum_eq_sum (s := range ((N' i + 1 - d)/2))
      (fun j hj => ite_eq_right (mt mem_range.mpr hj) : ∀ j ∉ range ((N' i + 1 - d)/2), b i j = 0)]
    exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  refine tendsto_tsum_of_dominated_convergence ((summable_nat_add_iff d).mpr hu) ?_ ?_
  · intro j
    have h₁ := (Real.continuous_cos.tendsto _).comp (hp.mul_const (↑(j+d:ℕ):ℝ))
    have h₂ := (Complex.continuous_re.tendsto _).comp ((mode_tendsto hβ e f k (j+d)).comp hn)
    refine (h₁.mul h₂).congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (2*j+d+2))] with i hi
    exact (ite_eq_left (by omega : j < (N' i + 1 - d)/2)).symm
  filter_upwards [hn.eventually (eventually_ge_atTop (2*n))] with i hi
  intro j
  unfold b
  split
  · exact (cos_re_bound _ _).trans (inside_bound hβ e (abs_nonneg _)
      (fun c => ha c (mem_univ _)) hc h₀ hs hi (by omega) k)
  rw [norm_zero]
  exact mul_nonneg (pow_nonneg (ratio_nonneg C hβ e h₀) _) (by positivity)

omit [Nonempty C] in
theorem split_coefficient (p : ℝ) (a : ℕ → ℝ)
    (h : Summable (fun j : ℤ => cos (p*j) * a j.natAbs)) :
    (∑' j : ℤ, cos (p*j) * a j.natAbs) =
      (∑' j : ℕ, cos (p*j) * a j) + ∑' j : ℕ, cos (p*(j+1:ℕ)) * a (j+1) := by
  have he := tsum_of_nat_of_neg_add_one (f := fun j : ℤ => cos (p*j) * a j.natAbs)
    (h.comp_injective (show Function.Injective (fun j : ℕ => (j:ℤ)) from Int.ofNat_injective))
    (h.comp_injective (show Function.Injective (fun n : ℕ => -((n:ℤ)+1)) from
      fun i j he => by dsimp at he;omega))
  simpa only [Int.natAbs_neg, Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) zero_le_one,
    Int.natAbs_one, Int.natAbs_natCast, Int.cast_neg, Int.cast_add, Int.cast_one,
    Int.cast_natCast, mul_neg, Real.cos_neg, Nat.cast_add,Nat.cast_one] using he

theorem coefficient_limit (hβ : 0 ≤ β) (e : ℝ) (hc : ∑ c, f c = 0)
    (hn : Tendsto N' l atTop) (hp : Tendsto P l (𝓝 p))
    (hP : ∀ᶠ i in l, ∃ m : ℤ, P i*N' i = 2*π*m) (k : ℤ) :
    Tendsto (fun i => ringCoefficient e β f (P i) k (N' i)) l
      (𝓝 (coefficient e β f p k)) := by
  have h := coefficients_summable hβ e hc p k
  have hx := (half_limit hβ e hc hn hp k 0 (by decide)).add
    (half_limit hβ e hc hn hp k 1 le_rfl)
  rw [coefficient,split_coefficient p (fun j => (lineMode e β f k j).re) h]
  simp only [Nat.sub_zero, Nat.add_zero, Nat.add_sub_cancel] at hx
  refine hx.congr' ?_
  filter_upwards [hP] with i hi
  exact (split_ring hβ e f hi k).symm

end Quench.Potts.Spatial
end
