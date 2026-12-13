module

public import Quench.Protocol.HeatVariation

/-!
# Concatenation of signed imaginary-time controls

A program starts with the identity and evolves for consecutive
nonnegative durations under arbitrary self-adjoint fields. Only
the values on the open intervals matter. Every such program
supplies a continuous solution of the integral equation, so the
ordered exponential at its endpoint is the partition series.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

theorem integral_split_open {a b t : ℝ} {f : ℝ → ℂ} (ha : a ≤ b) (hb : b ≤ t)
    (h₁ : IntegrableOn f (Ioo a b)) (h₂ : IntegrableOn f (Ioo b t)) :
    IntegrableOn f (Ioo a t) ∧
    (∫ s in Ioo a t, f s) = (∫ s in Ioo a b, f s) + ∫ s in Ioo b t, f s := by
  have hi {u v : ℝ} (h : u ≤ v) :
      IntervalIntegrable f volume u v ↔ IntegrableOn f (Ioo u v) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h,integrableOn_Ioc_iff_integrableOn_Ioo]
  have h₃ := (hi ha).mpr h₁
  have h₄ := (hi hb).mpr h₂
  refine ⟨(hi (ha.trans hb)).mp (h₃.trans h₄),?_⟩
  simpa only [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le (ha.trans hb),integral_Ioc_eq_integral_Ioo] using
    (intervalIntegral.integral_add_adjacent_intervals h₃ h₄).symm

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {P Q U : ℝ → H →ₗ[ℂ] H}
    {A D T : H →ₗ[ℂ] H} {a b t s R : ℝ}

def extendHeat (ρ : Density H) (U : ℝ → H →ₗ[ℂ] H) (hT : T.IsSymmetric) (a s : ℝ) :=
  if s ≤ a then U s else heatedEvolution ρ hT (↑(s-a) : ℂ) * U a

theorem extendHeat_left (ρ : Density H) (U : ℝ → H →ₗ[ℂ] H) (hT : T.IsSymmetric)
    (hs : s ≤ a) : extendHeat ρ U hT a s = U s := ite_eq_left hs

theorem extendHeat_right (ρ : Density H) (U : ℝ → H →ₗ[ℂ] H) (hT : T.IsSymmetric)
    (hs : a ≤ s) :
    extendHeat ρ U hT a s = heatedEvolution ρ hT (↑(s-a) : ℂ) * U a := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp [extendHeat,heatedEvolution_zero]
  exact ite_eq_right h.not_ge

theorem PathContinuous.extend (h : PathContinuous U) (ρ : Density H) (hT : T.IsSymmetric)
    (a : ℝ) : PathContinuous (extendHeat ρ U hT a) := by
  intro x
  have he (s) : extendHeat ρ U hT a s x =
      if s ≤ a then U s x else heatedEvolution ρ hT (↑(s-a) : ℂ) (U a x) := by
    unfold extendHeat
    split <;> rfl
  simp only [he]
  exact (h x).if_le (heatedEvolution_path ρ hT a (U a x)) continuous_id continuous_const
    (fun s hs => by change s = a at hs; subst s; simp [heatedEvolution_zero])

theorem Volterra.extend (h : Volterra ρ P U a) (ha : 0 ≤ a)
    (hT : T.IsSymmetric) (hP : ∀ s ∈ Ioo a b, P s = -T) :
    Volterra ρ P (extendHeat ρ U hT a) b := by
  intro A t ht
  let f := variation ρ P (extendHeat ρ U hT a) A t
  by_cases he : t ≤ a
  · have hh : EqOn (variation ρ P U A t) f (Ioo 0 t) := by
      intro s hs
      simp only [f,variation,extendHeat_left ρ U hT (hs.2.le.trans he)]
    have hu := h A t ⟨ht.1,he⟩
    refine ⟨hu.1.congr_fun hh measurableSet_Ioo,?_⟩
    rw [extendHeat_left _ _ _ he,hu.2]
    exact setIntegral_congr_fun measurableSet_Ioo hh
  have hat := (lt_of_not_ge he).le
  let B := A * ρ.heat (↑(t-a) : ℂ)
  have h₁ : EqOn (variation ρ P U B a) f (Ioo 0 a) := by
    intro s hs
    simp only [variation,B,f,extendHeat_left ρ U hT hs.2.le,mul_assoc]
    rw [← mul_assoc (ρ.heat _) (ρ.heat _),← State.heat_add,← ofReal_add,
      sub_add_sub_cancel]
  have h₂ : EqOn (variation ρ (fun _ => -T)
      (fun r => heatedEvolution ρ hT (↑(r-a) : ℂ) * U a) A t) f (Ioo a t) := by
    intro s hs
    simp only [variation,f,extendHeat_right ρ U hT hs.1.le,hP s ⟨hs.1,hs.2.trans_le ht.2⟩]
  have hv := h B a ⟨ha,le_rfl⟩
  have hi : IntegrableOn f (Ioo a t) :=
    ((heat_variation_continuous ρ hT A (U a) a t).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).congr_fun h₂ measurableSet_Ioo
  have hi' := integral_split_open ha hat (hv.1.congr_fun h₁ measurableSet_Ioo) hi
  refine ⟨hi'.1,?_⟩
  rw [extendHeat_right _ _ _ hat,hi'.2,← setIntegral_congr_fun measurableSet_Ioo h₁,
    ← setIntegral_congr_fun measurableSet_Ioo h₂,← hv.2,heat_variation ρ hT A (U a) hat]
  have hh : B * ρ.heat a = A * ρ.heat t := by
    rw [show B = _ from rfl,mul_assoc,← State.heat_add,← ofReal_add,sub_add_cancel]
  rw [hh]
  unfold B
  abel

inductive Program (ρ : Density H) (P : ℝ → H →ₗ[ℂ] H) : ℝ → (H →ₗ[ℂ] H) → Prop
  | start : Program ρ P 0 1
  | step {a b : ℝ} {D T : H →ₗ[ℂ] H} (prev : Program ρ P a D)
      (hab : a ≤ b) (hT : T.IsSymmetric) (hP : ∀ s ∈ Ioo a b, P s = -T) :
      Program ρ P b (heatedEvolution ρ hT (↑(b-a) : ℂ) * D)

theorem Program.nonneg (h : Program ρ P a D) : 0 ≤ a := by
  induction h with
  | start => exact le_rfl
  | step _ hab _ _ ih => exact ih.trans hab

theorem Program.congr (h : Program ρ P a D) (he : EqOn P Q (Ioo 0 a)) :
    Program ρ Q a D := by
  induction h with
  | start => exact .start
  | step prev hab hT hp ih =>
    exact .step (ih (he.mono (Ioo_subset_Ioo_right hab))) hab hT
      (fun s hs => (he ⟨prev.nonneg.trans_lt hs.1,hs.2⟩).symm.trans (hp s hs))

theorem Program.path (h : Program ρ P a D) :
    ∃ U : ℝ → H →ₗ[ℂ] H, PathContinuous U ∧ U a = D ∧ Volterra ρ P U a := by
  induction h with
  | start =>
    refine ⟨fun _ => 1,fun _ => continuous_const,rfl,?_⟩
    intro A t ht
    have he := le_antisymm ht.2 ht.1
    subst t
    simp [State.heat_zero]
  | step prev hab hT hp ih =>
    obtain ⟨U,hu,he,hv⟩ := ih
    exact ⟨_,hu.extend ρ hT _,(extendHeat_right ρ U hT hab).trans
      (congrArg (_ * ·) he),hv.extend prev.nonneg hT hp⟩

variable [Fintype κ] {X : κ → H →ₗ[ℂ] H} {c : Profile κ}

theorem Program.expansion (h : Program ρ (sourceMap X c) 1 D) (hρ : ρ.Faithful)
    (hc : BoundedField c R) :
    HasSum (orderTerm (records ρ X) (insertions c)) (LinearMap.trace ℂ H D) := by
  obtain ⟨_,hu,he,hv⟩ := h.path
  rw [← he]
  exact hv.expansion hρ hc hu

theorem Program.partition (h : Program ρ (sourceMap X c) 1 D) (hρ : ρ.Faithful)
    (hc : BoundedField c R) :
    Quench.Protocol.partition (records ρ X) c = LinearMap.trace ℂ H D :=
  (h.expansion hρ hc).tsum_eq

end Quench.Protocol
end
