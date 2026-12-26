import Kpz.ThermalPressure.JointPoly
import Kpz.ThermalPressure.PhaseSine
import Kpz.Profile.WaveCyclicFull

/-!
# The sine symbol on the spectrum

On the spectrum of a joint model the rows at real rapidities are
continuous phases, so the symbol that approximates the sine test,
evaluated on these phases, is a polynomial in phases and conjugate
phases. Its total weight is that of the product of the band factors and
its degree is the length of the word plus the number of band factors.
For any family that agrees with the phases at every real rapidity
almost everywhere, the symbol agrees with this polynomial almost
everywhere. Test vectors with bounded spectral coordinates exist, and
their distance to a vector in the cyclic orbit is the mean square
distance of the coordinates.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators ComplexConjugate InnerProductSpace

namespace Kpz.ThermalPressure

open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℕ} {R : RowIndex d × ℝ → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

namespace Model

variable (A : Model E R ρ)

/-- The phases of the rows, as functions of the real part of the rapidity. -/
def phases (i : RowIndex d) (x : X) (z : ℂ) : ℂ := A.row (i,z.re) x

omit [CompactSpace X] [T2Space X] in
lemma phases_unit (i : RowIndex d) (x : X) (z : ℂ) : ‖A.phases i x z‖ = 1 :=
  A.row_unit _ x

open SineSymbol Riemann

variable {A}

omit [CompactSpace X] [T2Space X] in
lemma word_poly (site : RowIndex d) (c : ThermalHierarchy.Flows) (r : ℕ) (h t : ℝ) :
    A.IsPoly (wordLength c r h t) 1 (Frequency.word c r (A.phases site) h t) := by
  have hb (k : ℕ) : A.IsPoly 2 1
      (fun x => A.phases site x ((k*h : ℝ) : ℂ) * conj (A.phases site x 0)) := by
    have := (IsPoly.row (A := A) (site,k*h)).mul (IsPoly.conj_row (site,0)) zero_le_one
    refine (this.mono le_rfl (by norm_num)).congr fun x => ?_
    simp [phases]
  have hu (k : ℕ) (x : X) :
      ‖A.phases site x ((k*h : ℝ) : ℂ) * conj (A.phases site x 0)‖ = 1 := by
    rw [norm_mul,Complex.norm_conj,phases_unit,phases_unit,one_mul]
  have := IsPoly.prod (A := A) (Finset.range (Frequency.order c r + 1))
    (k := fun k => (⌊Frequency.weight c r h t k⌋).natAbs * 2) (Wt := fun _ => 1)
    (σ := fun k x => (A.phases site x ((k*h : ℝ) : ℂ) * conj (A.phases site x 0)) ^
      ⌊Frequency.weight c r h t k⌋)
    (fun k _ => (hb k).zpow (hu k) _) (fun _ _ => zero_le_one)
  exact (this.mono le_rfl (by simp)).congr fun x => rfl

omit [CompactSpace X] [T2Space X] in
lemma factor_poly (s : ℝ) (j : RowIndex d × ℝ) :
    A.IsPoly 1 ((Real.sqrt (1 + s^2))⁻¹ * (1 + |s|)) (fun x => factor s (A.row j x)) := by
  have h₁ := ((IsPoly.const (A := A) (1:ℂ)).mono (Nat.zero_le 1) le_rfl).add
    (((IsPoly.row (A := A) j).smul (-((s/2 : ℝ) : ℂ))).add
      ((IsPoly.conj_row (A := A) j).smul ((s/2 : ℝ) : ℂ)))
  have h₂ := h₁.smul (((Real.sqrt (1 + s^2))⁻¹ : ℝ) : ℂ)
  refine (h₂.mono le_rfl (le_of_eq ?_)).congr fun x => ?_
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    simp only [norm_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_div,
      abs_two,mul_one]
    ring
  · rw [factor]
    ring

omit [CompactSpace X] [T2Space X] in
lemma bandProd_poly (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ) (t : ℝ) :
    A.IsPoly ((rowSupport d M).card * (2*K)) (productWeight b M Δ K t)
      (bandProd A.phases b M Δ K t) := by
  have := IsPoly.prod (A := A) (rowSupport d M) (fun i _ => IsPoly.prod (Finset.range (2*K))
    (fun k _ => factor_poly (A := A) (t * cell b Δ K i k) (i,node Δ K k))
    (fun _ _ => by positivity)) (fun i _ => Finset.prod_nonneg fun _ _ => by positivity)
  refine (this.mono (by simp) le_rfl).congr fun x => ?_
  simp [bandProd,phases]

omit [CompactSpace X] [T2Space X] in
/-- The symbol on the phases is a polynomial in phases and conjugate phases. -/
theorem symbol_poly (site : RowIndex d) (c : ThermalHierarchy.Flows) (r : ℕ)
    (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ) (h t : ℝ) :
    A.IsPoly (wordLength c r h t + (rowSupport d M).card * (2*K)) (productWeight b M Δ K t)
      (symbol A.phases site c r b M Δ K h t) := by
  have hE := (word_poly (A := A) site c r h t).mul (bandProd_poly b M Δ K t) zero_le_one
  have hZ := (hE.smul (1/(2*Complex.I))).add (hE.conj.smul (-(1/(2*Complex.I))))
  refine (hZ.mono le_rfl (le_of_eq ?_)).congr fun x => ?_
  · simp only [norm_neg,norm_div,norm_one,norm_mul,Complex.norm_I,Complex.norm_two,one_mul]
    ring
  · rw [symbol]
    ring

omit [CompactSpace X] [T2Space X] in
/-- A family that agrees almost everywhere with the phases at every real rapidity has almost
everywhere the same symbol. -/
theorem symbol_ae [MeasurableSpace X] {μ : Measure X} {F : RowIndex d → X → ℂ → ℂ}
    (hF : ∀ i (u : ℝ), ∀ᵐ x ∂μ, F i x u = A.row (i,u) x) (site : RowIndex d)
    (c : ThermalHierarchy.Flows) (r : ℕ) (b : RowIndex d × ℝ → ℝ) (M Δ : ℝ) (K : ℕ) (h t : ℝ) :
    ∀ᵐ x ∂μ, symbol F site c r b M Δ K h t x = symbol A.phases site c r b M Δ K h t x := by
  have h₁ : ∀ᵐ x ∂μ, ∀ k ∈ Finset.range (Frequency.order c r + 1),
      F site x ((k*h : ℝ) : ℂ) = A.phases site x ((k*h : ℝ) : ℂ) :=
    (Filter.eventually_all_finset _).mpr fun k _ =>
      (hF site (k*h)).mono fun x hx => by rw [hx,phases,Complex.ofReal_re]
  have h₀ : ∀ᵐ x ∂μ, F site x 0 = A.phases site x 0 :=
    (hF site 0).mono fun x hx => by simpa [phases] using hx
  have h₂ : ∀ᵐ x ∂μ, ∀ i ∈ rowSupport d M, ∀ k ∈ Finset.range (2*K),
      F i x (node Δ K k) = A.phases i x (node Δ K k) :=
    (Filter.eventually_all_finset _).mpr fun i _ => (Filter.eventually_all_finset _).mpr
      fun k _ => (hF i (node Δ K k)).mono fun x hx => by rw [hx,phases,Complex.ofReal_re]
  filter_upwards [h₁,h₀,h₂] with x h₁ h₀ h₂
  exact symbol_congr h₁ h₀ h₂

end Model

section Vector

variable [MeasurableSpace X] [BorelSpace X] {e : H}

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
lemma L2_norm_sq {μ : Measure X} (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [L2.inner_def] at h
  have h' : ∫ x, ⟪f x,f x⟫_ℂ ∂μ = ((∫ x, ‖f x‖^2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
  rw [h'] at h
  apply Complex.ofReal_injective
  push_cast
  exact h.symm

lemma coeff_isometry (D : Transform ρ e) {x : H} (hx : x ∈ cyclicSpace ρ e) :
    ‖coeff D x‖ = ‖x‖ := by
  have h := inner_coeff D x hx
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have h' : ‖coeff D x‖^2 = ‖x‖^2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

/-- A test vector with bounded spectral coordinates `u`, and its distance to a vector of the
cyclic orbit. -/
theorem test_vector (D : Transform ρ e) (he : ‖e‖ = 1) {u : X → ℂ} (hu : Measurable u)
    (hu₁ : ∀ x, ‖u x‖ ≤ 1) (φ : C(X,ℂ)) :
    ∃ b : H, coeff D b =ᵐ[cyclicLaw ρ e] u ∧ ‖b‖ ≤ 1 ∧
      ‖b - ρ φ e‖^2 = ∫ x, ‖u x - φ x‖^2 ∂cyclicLaw ρ e := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability ρ e he
  have hm : MemLp u 2 (cyclicLaw ρ e) :=
    MemLp.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ hu₁)
  obtain ⟨y,hy⟩ := CyclicSpectrum.surjective D (hm.toLp u)
  have hc : coeff D y.val = hm.toLp u := by rw [coeff_mem D y.2]; exact hy
  have hcu : coeff D y.val =ᵐ[cyclicLaw ρ e] u := by rw [hc]; exact hm.coeFn_toLp
  have hφ : ρ φ e ∈ cyclicSpace ρ e := cyclicSpace_invariant _ _ _ _ (cyclicSpace_generator _ _)
  refine ⟨y.val,hcu,?_,?_⟩
  · rw [← coeff_isometry D y.2,hc]
    refine (Lp.norm_le_of_ae_bound zero_le_one ?_).trans (le_of_eq ?_)
    · filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx]; exact hu₁ x
    · simp [measureUnivNNReal]
  · rw [← coeff_isometry D (Submodule.sub_mem _ y.2 hφ),L2_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hcu,coeff_eval D φ,Lp.coeFn_sub (coeff D y.val) (coeff D (ρ φ e))]
      with x h₁ h₂ h₃
    rw [map_sub,h₃,Pi.sub_apply,h₁,h₂]

end Vector

end Joint

end Kpz.ThermalPressure
