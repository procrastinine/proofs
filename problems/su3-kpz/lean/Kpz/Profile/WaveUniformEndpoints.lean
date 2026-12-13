module

public import Kpz.Profile.WaveUniformPeaks
public import Kpz.Profile.WaveUniformColumn

/-!
# Half moments for changes of frame

The columns are grouped according to the subspaces from which
they come. After an orthogonal change of basis in each group,
their lengths are the singular values of the restrictions.
Deleting columns estimates the tail away from the largest length
in each group. An inverse-distance estimate controls the excluded
lengths without any condition on the relative sizes of the groups.
-/

@[expose] public section

noncomputable section

open Real Matrix Set MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n : ℕ}
  {A : Ξ → SquareMatrix n} {m : ℝ}

def Restricted (ν : Measure Ξ) (A : Ξ → SquareMatrix n) (m : ℝ) : Prop :=
  ∃ (t : ℕ) (P : Groups n t) (f d : Ξ × Fin n → ℝ), (t:ℝ) ≤ m ∧
    Measurable f ∧ Measurable d ∧ P.Largest ν f ∧ P.Deletion ν f ∧
    (∀ i : Fin n, ∀ u : ℝ, 1 ≤ u → ν {ξ | u < d (ξ,i)} ≤ ENNReal.ofReal (n/u)) ∧
    ∀ᵐ ξ ∂ν, (∀ i, 0 ≤ d (ξ,i)) ∧
      (∀ b, f (ξ,P.peak b)^2 ≤ ∑ i ∈ P.block b, d (ξ,i)) ∧
      ∃ U : SquareMatrix n, Uᴴ * U = 1 ∧ ∀ i, f (ξ,i) = colLength (A ξ * U) i

private lemma compare_half {t : ℝ} (ht : 0 ≤ t) (hm : t ≤ m) :
    2*√(2*√t) + √(2*√t) ≤ 2*√(5.1*√m) := by
  have := ht.trans hm
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 2*√t),
    Real.sq_sqrt (by positivity : 0 ≤ 5.1*√m),Real.sqrt_le_sqrt hm,Real.sqrt_nonneg t]

variable [IsProbabilityMeasure ν]

lemma Restricted.half (h : Restricted ν A m) (F : Factor ν n) (hn : 0 < n)
    {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ x, 0 ≤ φ x)
    (hb : ∀ᵐ ξ ∂ν, ∀ U : SquareMatrix n, Uᴴ * U = 1 →
      ∑ i : Fin n, φ (logarithms (F.value ξ) i.val) ≤ ∑ i, √(colLength (A ξ * U) i)) :
    Integrable φ (F.law hn : Measure ℝ) ∧
      (∫ x, φ x ∂(F.law hn : Measure ℝ)) ≤ 2*√(5.1*√m) := by
  obtain ⟨t,P,f,d,ht,hf,hd,hl,hr,he,hp₁⟩ := h
  let _ := Factor.draw_probability ν hn
  have ht₀ := P.count_pos hn
  have ht₁ : 1 ≤ √(t:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast ht₀)
  obtain ⟨h₁,h₂⟩ := sqrt_tail (ν := Factor.draw ν n) (P.rest_measurable hf)
    (K := 2*√t) (by linarith only [ht₁]) (fun _ hu => hr.tail hl hf hn hu)
  obtain ⟨h₃,h₄⟩ := Groups.extra_mean hn ht₀ P.count_le hd he
  have hmono := F.law_mono hn hm hp (h₁.add h₃)
  have hpoint : ∀ᵐ ξ ∂ν, ∑ i : Fin n, φ (logarithms (F.value ξ) i.val) ≤
      ∑ i, (√(P.rest f (ξ,i)) + Groups.extra n t (d (ξ,i))) := by
    filter_upwards [hb,hp₁] with ξ hu hs
    obtain ⟨hd₀,hh,U,hU,heq⟩ := hs
    have hnn (i : Fin n) : 0 ≤ f (ξ,i) := (heq i).symm ▸ Real.sqrt_nonneg _
    have hbound := hu U hU
    simp_rw [← heq] at hbound
    exact hbound.trans (P.with_peaks hn f d ξ hnn hh hd₀)
  obtain ⟨hi,hbound⟩ := hmono hpoint
  refine ⟨hi,hbound.trans ?_⟩
  simp only [Pi.add_apply, integral_add h₁ h₃]
  exact (add_le_add h₂ h₄).trans (compare_half (by positivity) ht)

def Frame (F : Factor ν n) (m : ℝ) :=
  (Restricted ν F.value m ∨ Restricted ν (fun ξ => (F.value ξ)ᴴ) m) ∧
  (Restricted ν (fun ξ => (F.value ξ)⁻¹ᴴ) m ∨ Restricted ν (fun ξ => (F.value ξ)⁻¹) m)

theorem Frame.endpoint {F : Factor ν n} (h : Frame F m) (hn : 0 < n) :
    Endpoint (F.law hn) m := by
  have hf : Integrable (fun x => exp (x/2)) (F.law hn : Measure ℝ) ∧
      (∫ x, exp (x/2) ∂(F.law hn : Measure ℝ)) ≤ 2*√(5.1*√m) := by
    rcases h.1 with hp|hp
    · exact hp.half F hn (by fun_prop) (fun _ => (Real.exp_pos _).le)
        (F.invertible.mono (fun _ ha _ hu => columns_bound ha hu))
    exact hp.half F hn (by fun_prop) (fun _ => (Real.exp_pos _).le)
      (F.invertible.mono (fun _ ha _ hu => columns_adjoint ha hu))
  have hb : Integrable (fun x => exp (-x/2)) (F.law hn : Measure ℝ) ∧
      (∫ x, exp (-x/2) ∂(F.law hn : Measure ℝ)) ≤ 2*√(5.1*√m) := by
    rcases h.2 with hm|hm
    · exact hm.half F hn (by fun_prop) (fun _ => (Real.exp_pos _).le)
        (F.invertible.mono (fun _ ha _ hu => columns_reverse ha hu))
    exact hm.half F hn (by fun_prop) (fun _ => (Real.exp_pos _).le)
      (F.invertible.mono (fun _ ha _ hu => columns_inverse ha hu))
  exact ⟨hf.1,hb.1,hf.2,hb.2⟩

end Kpz.Profile.UniformColour.Certificate.Angular
