module

public import Quench.Protocol.WordPerturbation

/-!
# Thermal words in a family of finite systems

A uniform even-moment cap provides both hypotheses on separated
words in the pulse criterion. At each order it also gives the
factorial estimate on the absolute integral. The label space need
only be finite in the results summing over all label lists.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {κ : Type*} {n : ℕ} {x : Angles n} {C b ε : ℝ}

theorem Ordered.modulus (_ho : Ordered x) (C b : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ (C*4^b)^n * gapProduct b (finRotate n) x / R < ε := by
  let A := (C*4^b)^n * gapProduct b (finRotate n) x
  refine ⟨max 0 (A/ε)+1,by positivity,?_⟩
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [mul_comm ε]
  exact (div_lt_iff₀ hε).mp ((le_max_right 0 (A/ε)).trans_lt (lt_add_one _))

section Single
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {X : κ → H →ₗ[ℂ] H}

theorem ThermalFields.continuousAt (h : ThermalFields ρ X C b)
    (l : Fin n → κ) (ho : Ordered x) : ContinuousAt (records ρ X n l) x := by
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨R,hr,hb⟩ := ho.modulus C b hε
  filter_upwards [ho.gapLine R] with y hy
  rw [dist_eq_norm]
  exact (h.perturbation l ho hy.1 hr hy.2).trans_lt hb

theorem ThermalFields.measurable (h : ThermalFields ρ X C b)
    (n : ℕ) (l : Fin n → κ) : Measurable (records ρ X n l) := by
  classical
  have hc : ContinuousOn (records ρ X n l) {x | Ordered x} :=
    fun _ hx => (h.continuousAt l hx).continuousWithinAt
  have hm := hc.measurable_piecewise (continuousOn_const (c := (0:ℂ)))
    (isOpen_ordered n).measurableSet
  have he : Set.piecewise {x | Ordered x} (records ρ X n l) (fun _ => (0:ℂ)) =
      records ρ X n l := by
    funext x
    by_cases ho : Ordered x
    · simp [ho]
    simp [records,ho]
  rwa [he] at hm

end Single

variable {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    {ρ : ∀ i, Density (H i)} {X : ∀ i, κ → H i →ₗ[ℂ] H i} {d : Filter ι}

theorem angleBound_of_thermal (h : ∀ i, ThermalFields (ρ i) (X i) C b) [Nonempty ι] :
    AngleBound (fun i => records (ρ i) (X i)) (C*4^b) b where
  constant := mul_nonneg (h (Classical.arbitrary ι)).constant.le (by positivity)
  exponent := (h (Classical.arbitrary ι)).exponent
  threshold := (h (Classical.arbitrary ι)).threshold
  support _ _ _ _ ho := by simp [records,ho]
  meas i n l := (h i).measurable n l
  estimate i _ l _ ho := ⟨_,(h i).pointwise l ho⟩

theorem stableWords_of_thermal (h : ∀ᶠ i in d, ThermalFields (ρ i) (X i) C b) :
    StableWords d (fun i => records (ρ i) (X i)) := by
  intro n l x ho ε hε
  obtain ⟨R,hr,hb⟩ := ho.modulus C b hε
  exact ⟨_,ho.gapLine R,h.mono fun i hi _ hy =>
    ((hi.perturbation l ho hy.1 hr hy.2).trans_lt hb).le⟩

end Quench.Protocol
end
