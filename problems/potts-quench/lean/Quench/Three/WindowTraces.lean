module

public import Quench.Three.WindowPressure

/-!
# The cost of shortening both propagators by a small fraction
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

open SpinTorus

variable {n m h : ℕ} {p q d u θ K δ : ℝ}

local notation "c₃" => (2*π/15:ℝ)

theorem window_coefficient (hp : 0 < p) (hd : 0 < d) (hθ : p/(p+d) < θ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, p*n/⌊θ*m⌋₊ ≤ (p+d)*n/m := by
  have ht : 0 < θ := (by positivity : 0 < p/(p+d)).trans hθ
  have h₁ : Tendsto (fun m : ℕ => (⌊θ*m⌋₊:ℝ)/m) atTop (𝓝 θ) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun m : ℕ => ⌊θ*m⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht)
  filter_upwards [h₁.eventually (lt_mem_nhds hθ),eventually_gt_atTop 0,
    h₂.eventually (eventually_gt_atTop 0)] with m he hm h
  intro n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at he
  linarith only [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α := ℝ) n)]

theorem window_absorb (K : ℝ) (hd : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ C : ℝ, 0 < C → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      (n:ℝ) ≤ K*m*log m → C * exp (3*d*n/m) ≤ (m:ℝ)^δ := by
  let d := δ/(6*(|K|+1))
  have h : 0 < d := by unfold d; positivity
  have h₁ : 3*d*K ≤ δ/2 := by
    have he : 6*(|K|+1)*d = δ := mul_div_cancel₀ _ (by positivity)
    nlinarith [le_abs_self K]
  refine ⟨d,h,fun C _ => ?_⟩
  have h₂ := (tendsto_rpow_atTop (half_pos hd)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h₂.eventually (eventually_ge_atTop C),eventually_gt_atTop 0] with m hc hm
  intro n hn
  rw [← add_halves δ,rpow_add (by positivity)]
  refine mul_le_mul hc ?_ (exp_pos _).le (by positivity)
  rw [rpow_def_of_pos (by positivity),exp_le_exp]
  have hh := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  calc
    _ ≤ 3*d*(K*m*log m)/m := by gcongr
    _ = 3*d*K*log m := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right h₁ hh).trans_eq (by ring)

/-- At a circumference of order M log M, sacrificing a sufficiently
small fraction of the propagation costs less than any given power of M.
Both terms use the energy of the finite ring vacuum. -/
theorem window_traces (K : ℝ) (hd : 0 < δ) :
    ∃ θ₀ ∈ Set.Ioo (0:ℝ) 1, ∀ θ ∈ Set.Ioo θ₀ (1:ℝ), ∀ᶠ M : ℕ in atTop,
      ∀ L : ℕ, M ≤ L → (L:ℝ) ≤ K*M*Real.log M → ∀ t : ℝ, |t-M| ≤ 1 →
      ∀ S : RowSpectrum Colour L,
        (∑ i, (S.line i).square (ringVacuum Colour L) ell ^ ⌊θ*M⌋₊) +
        (∑ i, Real.exp (-((⌊θ*M⌋₊:ℝ)*(S.line i).gap (ringVacuum Colour L) ell))) ≤
          (M:ℝ)^δ * heatSize Colour ell L t := by
  obtain ⟨d,hd,ha⟩ := window_absorb K hd
  let p := c₃ + d
  have hp : c₃ < p := lt_add_of_pos_right _ hd
  have hp' : 0 < p := by unfold p; positivity
  obtain ⟨U,hU,hu⟩ := row_upper hp
  obtain ⟨V,hV,hv⟩ := heat_upper hp
  have hl := heat_lower (show c₃-d < c₃ by linarith)
  have he : 0 < p/(p+d) := by positivity
  refine ⟨_,⟨he,(div_lt_one (by positivity)).mpr (by linarith)⟩,?_⟩
  intro θ hθ
  have hθ' := he.trans hθ.1
  have h₂ : Tendsto (fun m : ℕ => ⌊θ*m⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hθ')
  let C := (U+V)*exp (2*penalty Colour)
  filter_upwards [h₂.eventually (hu.and hv),hl,window_coefficient hp' hd hθ.1,
    ha C (by unfold C; positivity)] with m hh hw hi hC
  intro n hn hg t ht S
  have h₃ : ⌊θ*m⌋₊ ≤ n := le_trans (Nat.floor_le_floor
    (show θ*m ≤ (m:ℝ) from mul_le_of_le_one_left (Nat.cast_nonneg _) hθ.2.le))
    (by simpa using hn)
  have h₄ := hw n hn t (by linarith [(abs_le.mp ht).2])
  have h₅ := heatSize_pos Colour ell n t
  change S.squareSize ell ⌊θ*m⌋₊ + _ ≤ _
  rw [← S.heat_trace (ringVacuum Colour n) ell _]
  refine (add_le_add (hh.1 n h₃ S) (hh.2 n h₃)).trans ?_
  rw [← add_mul]
  calc
    _ ≤ (U+V)*exp ((p+d)*n/m) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hi n)) (by positivity)
    _ = (U+V)*exp (3*d*n/m)*exp ((c₃-d)*n/m) := by
      rw [mul_assoc,← exp_add]; unfold p; congr 2; ring
    _ ≤ (U+V)*exp (3*d*n/m)*(exp (2*penalty Colour)*heatSize Colour ell n t) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = C * exp (3*d*n/m) * heatSize Colour ell n t := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC _ hg) h₅.le

end Quench.Potts.Three
end
