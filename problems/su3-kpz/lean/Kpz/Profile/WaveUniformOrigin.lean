module

public import Kpz.Profile.WaveUniformFixed

/-!
# Moving a positive line approximation to any rapidity

The approximation at the origin uses finitely many widths and
integer multiplicities. Translating their joint law with the local
momentum preserves the error exactly, without a pointwise choice
of the translation on the sample space.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {n : ℕ}

def Origin (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) (n : ℕ) : Prop :=
  ∀ (t ε : ℝ), 0 < t → 0 < ε →
    ∃ (m : ℕ) (r : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ i, 0 < r i ∧ r i ≤ ε) ∧
      (∑ i, (k i : ℝ)*r i^2) = ((n:ℝ)+1)*t ∧
      Integrable (fun y => ‖(∏ i, F y (r i,0)^k i) - phase (t*D.p 0 y)‖^2) D.ν ∧
      (∫ y, ‖(∏ i, F y (r i,0)^k i) - phase (t*D.p 0 y)‖^2 ∂D.ν) ≤ ε

def Stationary (D : Cut Ω) (F : Ω → ℝ × ℝ → ℂ) : Prop :=
  ∀ (b : ℝ) (m : ℕ) (r : Fin m → ℝ), (∀ i, r i ∈ Ioc (0:ℝ) 1) →
    D.ν.map (fun y => (D.p b y, fun i => F y (r i,b))) =
    D.ν.map (fun y => (D.p 0 y, fun i => F y (r i,0)))

theorem Origin.move (h : Origin D F n) (hs : Stationary D F)
    (hm : ∀ b, Measurable (D.p b)) (hf : ∀ z, Measurable (fun y => F y z))
    (b : ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (k : Fin m → ℕ),
      (∀ i, 0 < r i ∧ r i ≤ ε) ∧
      (∑ i, (k i : ℝ)*r i^2) = ((n:ℝ)+1)*t ∧
      Integrable (fun y => ‖(∏ i, F y (r i,b)^k i) - phase (t*D.p b y)‖^2) D.ν ∧
      (∫ y, ‖(∏ i, F y (r i,b)^k i) - phase (t*D.p b y)‖^2 ∂D.ν) ≤ ε := by
  obtain ⟨m,r,k,hr,hk,hi,ha⟩ := h t ε ht he
  refine ⟨m,r,k,hr,hk,?_⟩
  let X (a : ℝ) (y : Ω) := (D.p a y, fun i => F y (r i,a))
  let G (p : ℝ × (Fin m → ℂ)) := ‖(∏ i, p.2 i ^ k i) - phase (t*p.1)‖^2
  have hX (a : ℝ) : Measurable (X a) :=
    (hm _).prodMk (Measurable.of_eval fun i => hf (r i,a))
  have hG : Measurable G := by
    have hv : Measurable (fun p : ℝ × (Fin m → ℂ) => ∏ i, p.2 i ^ k i) :=
      Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).pow_const _
    exact (hv.sub (by unfold phase; fun_prop)).norm.pow_const _
  have hp : D.ν.map (X b) = D.ν.map (X 0) := hs b m r (fun i => ⟨(hr i).1,(hr i).2.trans hu⟩)
  change Integrable (G ∘ X b) D.ν ∧ (∫ y, G (X b y) ∂D.ν) ≤ ε
  rw [← integrable_map_measure hG.aestronglyMeasurable (hX b).aemeasurable,
    ← integral_map (hX b).aemeasurable hG.aestronglyMeasurable,hp,
    integrable_map_measure hG.aestronglyMeasurable (hX 0).aemeasurable,
    integral_map (hX 0).aemeasurable hG.aestronglyMeasurable]
  exact ⟨hi,ha⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
