module

public import Kpz.Profile.WaveUniformFrameDrift
public import Kpz.Profile.WaveUniformProjections
public import Kpz.Profile.WaveUniformQuotient

/-!
# A random product with two endpoint factors

The product has a change of frame at each end, a drift, and
a fixed number of centred factors. We apply the deterministic
triangle inequality before averaging, so no independence of
consecutive factors is required.
-/

@[expose] public section

noncomputable section

open Real Set Matrix MeasureTheory
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n k : ℕ} {a : ℝ}

def amplitude (Y : Ξ → SquareMatrix n) (ξ : Ξ) := √(stretchSq (Y ξ))

lemma amplitude_norm {Y : Ξ → SquareMatrix n}
    (hm : Measurable (fun ξ => stretchSq (Y ξ))) :
    lpNorm (amplitude Y) 2 ν = size ν Y := by
  unfold amplitude
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.sqrt.aestronglyMeasurable]
  simp only [size,ENNReal.toReal_ofNat,rpow_two,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (stretchSq_nonneg _)]
  rw [Real.sqrt_eq_rpow,one_div]

lemma Factor.amplitude_mem [IsProbabilityMeasure ν] (F : Factor ν n) (hn : 0 < n)
    (hi : Integrable (fun x : ℝ => x^2) (F.law hn : Measure ℝ)) :
    MemLp (amplitude F.value) 2 ν := by
  apply (memLp_two_iff_integrable_sq F.measurable_sq.sqrt.aestronglyMeasurable).mpr
  simpa only [Real.sq_sqrt (stretchSq_nonneg _)] using F.integral_sq hn hi

lemma product_point {L M D : SquareMatrix n} {X : Fin k → SquareMatrix n}
    (hl : L.det ≠ 0) (hm : M.det ≠ 0) (hd : Drift D a) (hx : ∀ i, (X i).det ≠ 0) :
    √(stretchSq (L * (List.ofFn X).prod * D * M)) ≤
      √(stretchSq L) + √(stretchSq M) + (∑ i, √(stretchSq (X i))) + |a| * √n := by
  obtain ⟨hv,he⟩ := stretch_list X hx
  have h₁ : (L * (List.ofFn X).prod).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hl hv
  have h₂ : (L * (List.ofFn X).prod * D).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero h₁ hd.invertible
  linarith only [stretch_triangle h₂ hm,stretch_triangle h₁ hd.invertible,stretch_triangle hl hv,hd.bound,he]

def Split (ν : Measure Ξ) (Y : Ξ → SquareMatrix n) (L M : Factor ν n)
    (X : Fin k → Factor ν n) (a : ℝ) : Prop :=
  ∀ᵐ ξ ∂ν, ∃ D : SquareMatrix n, Drift D a ∧
    Y ξ = L.value ξ * (List.ofFn (fun i => (X i).value ξ)).prod * D * M.value ξ

variable {Y : Ξ → SquareMatrix n} {L M : Factor ν n} {X : Fin k → Factor ν n}

lemma Split.bound (h : Split ν Y L M X a) :
    ∀ᵐ ξ ∂ν, ‖amplitude Y ξ‖ ≤
      (amplitude L.value + amplitude M.value + (∑ i, amplitude (X i).value) +
        (fun _ : Ξ => |a| * √n)) ξ := by
  have hx : ∀ᵐ ξ ∂ν, ∀ i : Fin k, ((X i).value ξ).det ≠ 0 :=
    ae_all_iff.mpr fun i => (X i).invertible
  filter_upwards [L.invertible,M.invertible,hx,h] with ξ hl hm hx hξ
  obtain ⟨D,hd,he⟩ := hξ
  simp only [Pi.add_apply,Finset.sum_apply,amplitude,Real.norm_of_nonneg (Real.sqrt_nonneg _),he]
  exact product_point hl hm hd hx

variable [IsProbabilityMeasure ν]

theorem Split.average (h : Split ν Y L M X a)
    (hy : Measurable (fun ξ => stretchSq (Y ξ)))
    (hl : MemLp (amplitude L.value) 2 ν) (hm : MemLp (amplitude M.value) 2 ν)
    (hx : ∀ i, MemLp (amplitude (X i).value) 2 ν) :
    Integrable (fun ξ => stretchSq (Y ξ)) ν ∧
      size ν Y ≤ size ν L.value + size ν M.value + (∑ i, size ν (X i).value) + |a| * √n := by
  have hs : MemLp (∑ i, amplitude (X i).value) 2 ν :=
    memLp_finsetSum' _ fun i _ => hx i
  have ha := (hl.add hm).add hs
  have hb := ha.add (memLp_const (|a| * √n))
  have hf : AEStronglyMeasurable (amplitude Y) ν := hy.sqrt.aestronglyMeasurable
  constructor
  · have hi := (hb.mono' hf h.bound).integrable_sq
    simpa only [amplitude,Real.sq_sqrt (stretchSq_nonneg _)] using hi
  rw [← amplitude_norm hy,← toReal_eLpNorm]
  refine (ENNReal.toReal_mono hb.eLpNorm_ne_top (eLpNorm_mono_ae_real hf h.bound)).trans ?_
  rw [toReal_eLpNorm]
  refine (lpNorm_add_le ha (by norm_num)).trans (add_le_add ?_ ?_)
  · refine (lpNorm_add_le (hl.add hm) (by norm_num)).trans (add_le_add ?_ ?_)
    · simpa only [amplitude_norm L.measurable_sq, amplitude_norm M.measurable_sq] using
        (lpNorm_add_le (g := amplitude M.value) hl (by norm_num))
    refine (lpNorm_sum_le (f := fun i => amplitude (X i).value) (s := Finset.univ)
      (fun i _ => hx i) (by norm_num)).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => amplitude_norm (X i).measurable_sq
  rw [lpNorm_const (by norm_num) (by exact NeZero.ne ν),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- Each endpoint law refers to the full change of frame. The eight
other laws refer to the centred segments, including identity factors
when fewer segments occur. -/
def Factored (ν : Measure Ξ) [IsProbabilityMeasure ν] (Y : Ξ → SquareMatrix n) (m a : ℝ) : Prop :=
  ∃ (hn : 0 < n) (L M : Factor ν n) (X : Fin 8 → Factor ν n) (b c : Fin 8 → ℝ),
    Endpoint (L.law hn) m ∧ Endpoint (M.law hn) m ∧
      (∀ i, Block ((X i).law hn) (b i) (c i)) ∧ Split ν Y L M X a

/-- The two changes of frame use the geometry of the projections.
For transport on each quotient we need only the conditional squared
length estimates, in the forward or reversed direction. -/
def Transport (ν : Measure Ξ) (Y : Ξ → SquareMatrix n) (m a : ℝ) : Prop :=
  ∃ (L M : Factor ν n) (X : Fin 8 → Factor ν n),
    Frame L m ∧ Frame M m ∧ (∀ i, Segment (X i) m) ∧ Split ν Y L M X a

theorem Transport.factored {m : ℝ} (h : Transport ν Y m a)
    (hn : 0 < n) (hm : m ≤ (n:ℝ)/100) : Factored ν Y m a := by
  obtain ⟨L,M,X,hl,hk,hx,hs⟩ := h
  choose b c hb using fun i => (hx i).block hn hm
  exact ⟨hn,L,M,X,b,c,hl.endpoint hn,hk.endpoint hn,hb,hs⟩

lemma Factored.cost {m : ℝ} (h : Factored ν Y m a) (hy : ∀ i j, Measurable (fun ξ => Y ξ i j)) :
    Integrable (fun ξ => stretchSq (Y ξ)) ν ∧ changes m (size ν Y / √n - |a|) := by
  obtain ⟨hn,L,M,X,b,c,hl,hm,hx,hs⟩ := h
  have hY : Measurable (fun ξ => stretchSq (Y ξ)) := Finset.measurable_sum (Finset.range n)
    fun i _ => (logarithms_measurable hy i).pow_const 2
  obtain ⟨hi,he⟩ := hs.average hY (L.amplitude_mem hn hl.integrable_sq)
    (M.amplitude_mem hn hm.integrable_sq) (fun i => (X i).amplitude_mem hn (hx i).integrable_sq)
  refine ⟨hi,L.law hn,M.law hn,fun i => (X i).law hn,b,c,hl,hm,hx,?_⟩
  have hh (i : Fin 8) := (X i).rms hn (hx i).integrable_sq
  simp only [L.rms hn hl.integrable_sq,M.rms hn hm.integrable_sq,hh]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [← Finset.sum_div,← add_div,← add_div,sub_le_iff_le_add,div_le_iff₀ hp,add_mul,
    div_mul_cancel₀ _ hp.ne']
  exact he

end Kpz.Profile.UniformColour.Certificate.Angular
