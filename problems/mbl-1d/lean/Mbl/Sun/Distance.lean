module

public import Mbl.Sun.Projection

/-!
# Distance to regular functions of the Hamiltonian

A scalar distance replaces the choices of eigenvectors and approximate
conserved observables. It changes continuously with the Hamiltonian,
including at repeated energies. This lets us compare different boundary
conditions and average over configurations outside an interval.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H K Z U V : Matrix ι ι ℂ} {E G : ι → ℝ} {f : ℝ → ℝ} {w : ℝ}

omit [DecidableEq ι] in
lemma hsTriangle (A B C : Matrix ι ι ℂ) :
    Real.sqrt (hsSq (A - C)) ≤ Real.sqrt (hsSq (A - B)) + Real.sqrt (hsSq (B - C)) := by
  have hp := (abs_le.mp (pair_cs (A-B) (C-B))).1
  rw [hsSq_symm C B] at hp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (hsSq_nonneg _), add_sq, Real.sq_sqrt (hsSq_nonneg _),
    Real.sq_sqrt (hsSq_nonneg _)]
  have he := sub_pair (A-B) (C-B)
  rw [sub_sub_sub_cancel_right, hsSq_symm C B] at he
  linarith

omit [DecidableEq ι] in
theorem continuous_hsSq : Continuous (hsSq : Matrix ι ι ℂ → ℝ) :=
  (Complex.continuous_re.comp
    ((continuous_id'.star.mul continuous_id').matrix_trace)).div_const _

theorem Regular.stable (hf : Regular w f) (hw : 0 < w)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix ι ι ℂ))
    (he : coords U H = realDiag E) (hg : coords V K = realDiag G) :
    Real.sqrt (hsSq (dress U (f ∘ E) - dress V (f ∘ G))) ≤
      2 / w * Real.sqrt (hsSq (H-K)) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (hsSq_nonneg _), mul_pow, Real.sq_sqrt (hsSq_nonneg _),
    hsSq_two_bases hU hV (dress_coords hU _) (dress_coords hV _),
    hsSq_two_bases hU hV he hg, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (normSq_nonneg _)
  simp only [Function.comp_apply, ← Complex.ofReal_sub, normSq_ofReal, ← sq]
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf.lip (E i) (G j)) 2

/-- Possible root mean square errors at resolution w. -/
def errors (H Z : Matrix ι ι ℂ) (w : ℝ) : Set ℝ :=
  {d | ∃ (U : Matrix ι ι ℂ) (E : ι → ℝ) (f : ℝ → ℝ),
    U ∈ unitary (Matrix ι ι ℂ) ∧ coords U H = realDiag E ∧
    Regular w f ∧ Real.sqrt (hsSq (Z - dress U (f ∘ E))) = d}

def distance (H Z : Matrix ι ι ℂ) (w : ℝ) : ℝ := sInf (errors H Z w)

lemma errors_zero (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) (hw : 0 < w) :
    Real.sqrt (hsSq Z) ∈ errors H Z w := by
  refine ⟨_,_,fun _ => 0,hH.eigenvectorUnitary.property,coords_spectral hH,⟨?_,?_⟩,?_⟩
  · simp
  · intro x y
    rw [sub_self, abs_zero]
    positivity
  · have h : realDiag ((fun _ : ℝ => 0) ∘ hH.eigenvalues) = (0 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [realDiag, hij]
    rw [dress, h, mul_zero, zero_mul, sub_zero]

lemma errors_nonneg {d : ℝ} (h : d ∈ errors H Z w) : 0 ≤ d := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact Real.sqrt_nonneg _

lemma distance_le {d : ℝ} (h : d ∈ errors H Z w) : distance H Z w ≤ d :=
  csInf_le ⟨0,fun _ hy => errors_nonneg hy⟩ h

lemma le_distance {d : ℝ} (hH : H.IsHermitian) (hw : 0 < w)
    (h : ∀ x ∈ errors H Z w, d ≤ x) : d ≤ distance H Z w :=
  le_csInf ⟨_,errors_zero hH Z hw⟩ h

lemma distance_nonneg (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) (hw : 0 < w) :
    0 ≤ distance H Z w := le_distance hH hw (fun _ => errors_nonneg)

lemma distance_mem [Nonempty ι] (hH : H.IsHermitian)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) (hw : 0 < w) :
    distance H Z w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨distance_nonneg hH _ hw, (distance_le (errors_zero hH Z hw)).trans_eq ?_⟩
  rw [hsSq_sign hZ hZZ, Real.sqrt_one]

private lemma distance_sub (hH : H.IsHermitian) (hK : K.IsHermitian)
    (Z : Matrix ι ι ℂ) (hw : 0 < w) :
    distance H Z w - distance K Z w ≤ 2 / w * Real.sqrt (hsSq (H-K)) := by
  rw [sub_le_comm]
  refine le_distance hK hw ?_
  rintro _ ⟨V,G,f,hV,hG,hf,rfl⟩
  rw [sub_le_iff_le_add]
  have hU := hH.eigenvectorUnitary.property
  refine (distance_le (H := H) (Z := Z) (w := w)
    ⟨_,_,f,hU,coords_spectral hH,hf,rfl⟩).trans ?_
  refine (hsTriangle _ (dress V (f ∘ G)) _).trans ?_
  rw [hsSq_symm (dress V _)]
  exact add_le_add le_rfl (hf.stable hw hU hV (coords_spectral hH) hG)

theorem distance_stable (hH : H.IsHermitian) (hK : K.IsHermitian)
    (Z : Matrix ι ι ℂ) (hw : 0 < w) :
    dist (distance H Z w) (distance K Z w) ≤ 2 / w * Real.sqrt (hsSq (H-K)) := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨distance_sub hH hK Z hw, by rw [hsSq_symm]; exact distance_sub hK hH Z hw⟩


theorem distance_continuous (Z : Matrix ι ι ℂ) (hw : 0 < w) :
    Continuous (fun A : {A : Matrix ι ι ℂ // A.IsHermitian} => distance A.1 Z w) := by
  refine continuous_iff_continuousAt.mpr fun A => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun B : {B : Matrix ι ι ℂ // B.IsHermitian} =>
      2 / w * Real.sqrt (hsSq (B.1 - A.1))) :=
    continuous_const.mul (continuous_hsSq.comp (continuous_subtype_val.sub continuous_const)).sqrt
  have ht := (hc.tendsto A)
  simp only [sub_self, show hsSq (0 : Matrix ι ι ℂ) = 0 by simp [hsSq],
    Real.sqrt_zero, mul_zero] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun B => distance_stable B.2 A.2 Z hw) ht

set_option maxHeartbeats 650000 in
theorem distance_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix ι ι ℂ}
    (hm : StronglyMeasurable A) (ha : ∀ x, (A x).IsHermitian)
    (Z : Matrix ι ι ℂ) (hw : 0 < w) :
    Measurable (fun x => distance (A x) Z w) :=
  by
    let : MeasurableSpace (Matrix ι ι ℂ) := borel _
    let : BorelSpace (Matrix ι ι ℂ) := ⟨rfl⟩
    have hm' : Measurable (fun x => (⟨A x,ha x⟩ : {B : Matrix ι ι ℂ // B.IsHermitian})) :=
      hm.measurable.subtype_mk (p := Matrix.IsHermitian) (h := ha)
    have he := (distance_continuous Z hw).measurable.comp hm'
    exact he

theorem distance_integrable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix ι ι ℂ} (hm : StronglyMeasurable A) (ha : ∀ x, (A x).IsHermitian)
    (hZ : Z.IsHermitian) (hZZ : Z * Z = 1) (hw : 0 < w)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun x => (distance (A x) Z w)^2) μ :=
  Integrable.of_bound ((distance_measurable hm ha Z hw).pow_const 2).aestronglyMeasurable 1 <|
    Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (distance_nonneg (ha x) Z hw) (distance_mem (ha x) hZ hZZ hw).2

theorem Prepared.distance_sq {a c : ℝ} (hp : Prepared H Z w c a)
    (hH : H.IsHermitian) (hw : 0 < w) :
    (distance H Z w)^2 ≤ c * a := by
  obtain ⟨U,E,f,hU,hE,hf,hs⟩ := hp
  have h := pow_le_pow_left₀ (distance_nonneg hH Z hw)
    (distance_le ⟨U,E,f,hU,hE,hf,rfl⟩) 2
  rw [Real.sq_sqrt (hsSq_nonneg _)] at h
  exact h.trans hs

theorem worst_le_distance [Nonempty ι] (hH : H.IsHermitian) (hZ : Z.IsHermitian)
    (hZZ : Z * Z = 1) (hw : 0 < w) :
    worst H Z ≤ 2 * (distance H Z w)^2 := by
  rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
  suffices h : Real.sqrt (worst H Z / 2) ≤ distance H Z w from (Real.sqrt_le_iff.mp h).2
  refine le_distance hH hw ?_
  rintro d ⟨U,E,f,hU,hE,hf,rfl⟩
  apply Real.sqrt_le_sqrt
  have hp : Prepared H Z w 1 (hsSq (Z - dress U (f ∘ E))) :=
    ⟨U,E,f,hU,hE,hf,by simp⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith [hp.worst_le hH hZ hZZ]

end Mbl.Sun
