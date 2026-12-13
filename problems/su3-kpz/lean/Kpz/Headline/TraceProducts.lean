import Kpz.Headline.TracePoisson
import Kpz.Profile.WaveModel
import Kpz.Profile.LimitDiagonal

/-!
# The finite spectral distance for fixed row labels

A deterministic list of positive and negative labels gives a product
of unit phases. The physical cut pairings express the squared distance
to one as a normalized matrix trace. Polarization is performed before
taking the high-width limit.
-/

noncomputable section
open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate
namespace Kpz.Headline.Static
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
    {m d : ℕ} {a : Fin m → Fin (d-1)} {r : Fin m → RowLabel} {L M : List (Fin m)}

private lemma list_prod (f : Fin m → ℂ) (hl : L.Nodup) :
    (∏ i : Fin m, if i ∈ L then f i else 1) = (L.map f).prod := by
  rw [← Finset.prod_filter]
  have hv : Finset.univ.filter (fun i => i ∈ L) = L.toFinset := by ext; simp
  rw [hv,List.prod_toFinset _ hl]

private lemma signed_prod (f : Fin m → ℂ) (hn : (L++M).Nodup) :
    (∏ i : Fin m, if i ∈ L then f i else if i ∈ M then conj (f i) else 1) =
      (L.map f).prod * conj (M.map f).prod := by
  obtain ⟨hl,hm,hd⟩ := List.nodup_append.mp hn
  rw [← list_prod f hl,← list_prod f hm,map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ L
  · simp [h,show i ∉ M from fun hi => hd i h i hi rfl]
  simp [h,apply_ite (conj : ℂ →+* ℂ)]

def side (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L : List (Fin m)) (y : Ω) :=
  (L.map (fun i => F y (a i) ((r i).r,(r i).v))).prod

omit [MeasurableSpace Ω] in
lemma side_unit {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} (hu : ∀ y i z, ‖F y i z‖ = 1)
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L : List (Fin m)) (y : Ω) :
    ‖side F a r L y‖ = 1 := by
  induction L with
  | nil => simp [side]
  | cons i L ih =>
    change ‖F y (a i) ((r i).r,(r i).v) * side F a r L y‖ = 1
    rw [norm_mul,hu,ih,mul_one]

omit [MeasurableSpace Ω] in
lemma distance_side {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} (hu : ∀ y i z, ‖F y i z‖ = 1)
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (hn : (L++M).Nodup) (y : Ω) :
    distance F a r L M y = ‖side F a r L y-side F a r M y‖^2 := by
  let f := fun i => F y (a i) ((r i).r,(r i).v)
  rw [distance,signed_prod f hn]
  change ‖1-side F a r L y*conj (side F a r M y)‖^2 = _
  have hm := side_unit hu a r M y
  have hv : conj (side F a r M y)*side F a r M y = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hm,one_pow,Complex.ofReal_one]
  congr 1
  rw [← mul_one ‖1-side F a r L y*conj (side F a r M y)‖,← hm,← norm_mul,
    sub_mul,one_mul,mul_assoc,hv,mul_one,norm_sub_rev]

private lemma chord_polarization (a b : ℂ) :
    ‖a-b‖^2 = (conj (1-a)*(1-a)).re + (conj (1-b)*(1-b)).re - 2*(conj (1-a)*(1-b)).re := by
  rw [show a-b = (1-b)-(1-a) by ring,Complex.sq_norm,Complex.normSq_sub]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

private def pair (f g : ℝ × Ω → ℂ) (p : ℝ × Ω) :=
  (conj (1-f p)*(1-g p)).re / Dk p.1^2

private lemma polarized {f g : ℝ × Ω → ℂ} (N : ℝ)
    (hf : Integrable (pair f f) (brillouin ⊗ₘ κ))
    (hg : Integrable (pair g g) (brillouin ⊗ₘ κ))
    (hfg : Integrable (pair f g) (brillouin ⊗ₘ κ)) :
    let c := fun p => ‖f p-g p‖^2 / Dk p.1^2 / N^2
    Integrable c (brillouin ⊗ₘ κ) ∧
    (∫ p, c p ∂brillouin ⊗ₘ κ) =
      cutOverlap N κ f f + cutOverlap N κ g g - 2*cutOverlap N κ f g := by
  intro c
  have he : c = fun p => (pair f f p + pair g g p - 2*pair f g p)/N^2 := by
    funext p
    simp only [c,chord_polarization,pair]
    ring
  rw [he]
  have hj : Integrable (fun p => pair f f p + pair g g p) (brillouin ⊗ₘ κ) := hf.add hg
  have hi : Integrable (fun p => pair f f p+pair g g p-2*pair f g p) (brillouin ⊗ₘ κ) :=
    hj.sub (hfg.const_mul 2)
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,integral_sub hj (hfg.const_mul 2),integral_add hf hg,integral_const_mul]
  simp only [cutOverlap,pair]
  ring

def scaled (F : ℝ × Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L M : List (Fin m))
    (N : ℝ) (p : ℝ × Ω) := distance F a r L M p / Dk p.1^2 / N^2

variable [NeZero d] {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ} {T : ChargeSpectrum Q κ}
  {F : ℝ × Ω → Fin (d-1) → ℝ × ℝ → ℂ} {N R : ℝ}

/-- A fixed pair of ordered lists can be tested directly in the common
spectral space. Both sides use the same width rounding. -/
theorem scaled_trace
    (ha : ∀ i, height (a i) ≤ d)
    (hq : Q.IsHermitian) (ht : trace Q = 0) (hN : 0 < N)
    (hn : (L++M).Nodup) (hu : ∀ p i z, ‖F p i z‖ = 1)
    (hdiag : ∀ i, Diagonal T
      (physicalRow S hS ha (fun i => height_pos (a i)) r N i)
      (fun p => F p (a i) ((r i).r,(r i).v))) :
    Integrable (scaled F a r L M N) (brillouin ⊗ₘ κ) ∧
    (∫ p, scaled F a r L M N p ∂brillouin ⊗ₘ κ) =
      2*traceCost (blockUnitary (exteriorGates ha r N) L M)
        (quantumCharge (exteriorRows ha r N) Q L) (quantumCharge (exteriorRows ha r N) Q M) := by
  let ha₁ := fun i => height_pos (a i)
  let f := side F a r L
  let g := side F a r M
  have hL : Diagonal T (listRow S hS ha ha₁ r N L) f :=
    Diagonal.list (f := fun i p => F p (a i) ((r i).r,(r i).v)) fun i _ => hdiag i
  have hM : Diagonal T (listRow S hS ha ha₁ r N M) g :=
    Diagonal.list (f := fun i p => F p (a i) ((r i).r,(r i).v)) fun i _ => hdiag i
  have h₁ := physical_boundary S hS ha ha₁ r N hq ht hn.of_append_left
  have h₂ := physical_boundary S hS ha ha₁ r N hq ht hn.of_append_right
  have he : scaled F a r L M N = fun p => ‖f p-g p‖^2 / Dk p.1^2 / N^2 := by
    funext p
    rw [scaled,distance_side hu _ _ hn]
  rw [he]
  obtain ⟨hi,hh⟩ := polarized (f := f) (g := g) N (h₁.overlap_integrable hL h₁ hL)
    (h₂.overlap_integrable hM h₂ hM) (h₁.overlap_integrable hL h₂ hM)
  refine ⟨hi,hh.trans ?_⟩
  rw [h₁.overlap hL h₁ hL,h₂.overlap hM h₂ hM,h₁.overlap hL h₂ hM,
    h₁.self,h₂.self,physical_mixed S hS ha ha₁ r N hq ht hN hn,
    exteriorRows_charge ha r N ht,exteriorRows_charge ha r N ht,traceCost,
    scale_self,scale_self,scale_mixed]
  ring

theorem scaled_error (ha : ∀ i, height (a i) ≤ d)
    (hq : Q.IsHermitian) (ht : trace Q = 0)
    (hn : (L++M).Nodup) (hu : ∀ p i z, ‖F p i z‖ = 1)
    (hdiag : ∀ i, Diagonal T
      (physicalRow S hS ha (fun i => height_pos (a i)) r N i)
      (fun p => F p (a i) ((r i).r,(r i).v))) (hg : Geometry r R N) :
    Integrable (scaled F a r L M N) (brillouin ⊗ₘ κ) ∧
      |(∫ p, scaled F a r L M N p ∂brillouin ⊗ₘ κ) - 2*planeCost (height ∘ a) Q L M r| ≤
        2*costConstant Q*(1+(m:ℝ))^14*R^15*N^(-1/6:ℝ) := by
  obtain ⟨hi,he⟩ := scaled_trace ha hq ht hg.scale_pos hn hu hdiag
  have hs := hg.separated hn
  have hb := rectangular_cost (exteriorGates ha r N)
    (planeLaws_invariant d (height ∘ a)) hg (exteriorRows_moments ha r N) hn
    (orderPlanes_spec (height ∘ a) L M hs) hq ht (exteriorGates_block ha r hg.scale_pos hn)
  refine ⟨hi,?_⟩
  rw [he,planeCost_eq _ _ _ _ hs,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Fintype.card_fin] at hb
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Kpz.Headline.Static
