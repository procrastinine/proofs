module

public import Quench.Protocol.Segments

/-!
# Fractional traces on the imaginary slice

After the controlled intervals a free gap brings the total heat
to the reserved fraction. Preparing under the initial field on the
remaining interval produces the missing factor of the partition
ratio. This gives the exact normalized imaginary-time expansion.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {κ : Type*} {n : ℕ} {R S e : ℝ} {u : Angles n} {p q : Profile κ}

def switch (a : ℝ) (p q : Profile κ) : Profile κ := fun t => if t ≤ a then p t else q t

theorem BoundedField.switch (hp : BoundedField p R) (hq : BoundedField q S) (a : ℝ) :
    BoundedField (Quench.Protocol.switch a p q) (max R S) where
  nonneg := le_max_of_le_left hp.nonneg
  meas i := by
    simp only [Quench.Protocol.switch,ite_apply]
    exact Measurable.ite measurableSet_Iic (hp.meas i) (hq.meas i)
  bound t i := by
    unfold Quench.Protocol.switch
    split
    · exact (hp.bound t i).trans (le_max_left _ _)
    exact (hq.bound t i).trans (le_max_right _ _)

theorem boundedField_zero : BoundedField (0 : Profile κ) 0 :=
  ⟨le_rfl,fun _ => measurable_const,fun _ _ => (norm_zero).le⟩

def controls (c : ℕ → κ → ℝ) : {m : ℕ} → Angles m → Profile κ
  | 0, _ => 0
  | m+1, w => switch (∑ j, earlier w j) (controls c (earlier w)) (shiftSource (c (m+1)))

def mixedSource (c : ℕ → κ → ℝ) (e : ℝ) (u : Angles n) :=
  switch e (switch (∑ j, u j) (controls c u) 0) (shiftSource (c 0))

variable (c : ℕ → κ → ℝ)

theorem segments_controls (hu : ∀ j, 0 ≤ u j) : Segments (controls c u) c u := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Segments,controls]
    refine ⟨(ih (fun j => hu j.castSucc)).congr ?_ (fun _ => rfl),hu _,fun t ht => ?_⟩
    · intro s hs
      exact (ite_eq_left hs.2.le).symm
    exact ite_eq_right ht.1.not_ge

theorem segments_mixed (hu : ∀ j, 0 ≤ u j) (he : (∑ j, u j) ≤ e) :
    Segments (mixedSource c e u) c u := by
  apply (segments_controls c hu).congr _ (fun _ => rfl)
  intro s hs
  simp [mixedSource,switch,hs.2.le,hs.2.le.trans he]

variable [Fintype κ]

theorem controls_bounded (u : Angles n) : ∃ R, BoundedField (controls c u) R := by
  induction n with
  | zero => exact ⟨_,boundedField_zero⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := ih (earlier u)
    exact ⟨_,h.switch (shiftSource_bound (v := c (n+1)) le_rfl) _⟩

theorem mixedSource_bounded (e : ℝ) (u : Angles n) : ∃ R, BoundedField (mixedSource c e u) R := by
  obtain ⟨_,h⟩ := controls_bounded c u
  exact ⟨_,(h.switch boundedField_zero _).switch (shiftSource_bound (v := c 0) le_rfl) _⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {X : κ → H →ₗ[ℂ] H}
    (hX : ∀ i, (X i).IsSymmetric)

theorem mixed_program (ρ : Density H) (hu : ∀ j, 0 ≤ u j)
    (he : (∑ j, u j) ≤ e) (he' : e ≤ 1) :
    Program ρ (sourceMap X (mixedSource c e u)) 1
      (heatedEvolution ρ (field_symmetric hX (c 0)) (1-e) *
        (ρ.heat (e - I * ∑ j, imaginary u j) * pulseProduct ρ hX c (imaginary u))) := by
  have h := (segments_mixed c hu he).program ρ hX
  have h₁ : ∀ t ∈ Ioo (∑ j, u j) e, sourceMap X (mixedSource c e u) t = 0 := by
    intro t ht
    simp [sourceMap,mixedSource,switch,ht.2.le,ht.1.not_ge]
  have h₂ : ∀ t ∈ Ioo e 1, sourceMap X (mixedSource c e u) t = -field X (c 0) := by
    intro t ht
    rw [← sourceMap_shift X _ t]
    simp [sourceMap,mixedSource,switch,ht.1.not_ge]
  rw [imaginary_duration]
  simpa only [ofReal_sub,ofReal_one] using
    (h.free he h₁).step he' (field_symmetric hX (c 0)) h₂

theorem fractional_expansion (hρ : ρ.Faithful) (hu : ∀ j, 0 ≤ u j)
    (he : (∑ j, u j) ≤ e) (he' : e ≤ 1) :
    fractionalTrace ρ (gibbs ρ (field_symmetric hX (c 0))) hX c e (imaginary u) =
      normalized (1-e) (partition (records ρ X) (mixedSource c e u))
        (gibbsRatio ρ (field_symmetric hX (c 0))) := by
  obtain ⟨_,hb⟩ := mixedSource_bounded c e u
  have h := mixed_program c hX ρ hu he he'
  have hp := gibbsRatio_pos ρ (field_symmetric hX (c 0))
  rw [normalized,h.partition hρ hb,Real.rpow_def_of_pos hp,ofReal_exp,ofReal_mul,
    ofReal_sub,ofReal_one,heatedEvolution,smul_mul_assoc,map_smul,smul_eq_mul,
    mul_div_cancel_left₀ _ (exp_ne_zero _),fractionalTrace,mul_assoc]

end Quench.Protocol
end
