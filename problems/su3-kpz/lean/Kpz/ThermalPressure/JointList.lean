import Kpz.ThermalPressure.CutMarks
import Kpz.ThermalPressure.JointMomentum
import Kpz.ThermalPressure.JointSine

/-!
# Lists of rows on the spectrum

A row acts on the spectrum by multiplication by a unit phase, and its
transported vector is the increment of this phase divided by the momentum
factor. The vector of a list is therefore the increment of the product of
the phases. The squared distance of two such vectors, averaged over the
Poisson lists of a sampling law, becomes a spectral integral of a damped
cosine.
-/

noncomputable section

open Real Filter MeasureTheory ProbabilityTheory Kpz.Profile Kpz.Profile.Cut
open Kpz.ThermalPressure.Kernel Kpz.ThermalState.Fusion
open scoped Topology NNReal ENNReal InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure
open ThermalTransport
namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}
  [MeasurableSpace X] [BorelSpace X]

/-- The zero momentum has no spectral weight. -/
theorem Model.momentum_null (A : Model E R ρ) (D : Transform ρ e) (he : ‖e‖ = 1)
    (hc : e ∈ E.core) : ∀ᵐ x ∂cyclicLaw ρ e, A.delta x ≠ 0 := by
  let : IsProbabilityMeasure (cyclicLaw ρ e) := cyclicLaw_probability _ _ he
  obtain ⟨s,hs⟩ : ∃ s : Set X, s = {x | A.delta x = 0} := ⟨_,rfl⟩
  have hm : MeasurableSet s := by
    rw [hs]; exact A.delta_measurable (measurableSet_singleton 0)
  have hone (x) (hx : x ∈ s) : A.space 1 x = 1 := by
    rw [hs] at hx
    have h₁ : A.space (-1) x = 1 := (sub_eq_zero.mp hx).symm
    rw [A.space_apply,zpow_neg,zpow_one] at h₁
    exact inv_eq_one.mp h₁
  have h₀ : ∫ y in s, ‖coeff D e y‖^2 ∂cyclicLaw ρ e = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (integral_nonneg fun _ => sq_nonneg _)
    rw [zero_add]
    have hw := waveMass_nonneg E e
    obtain ⟨δ,hδ⟩ : ∃ δ, δ = min 1 (ε/(8*(waveMass E e+1))) := ⟨_,rfl⟩
    have hδ₀ : 0 < δ := by rw [hδ]; positivity
    have I : Arc A s 0 δ 1 := by
      refine ⟨hm,hδ₀,hδ ▸ min_le_left _ _,?_,?_,?_⟩
      · simp [Kpz.Setting.ph]
      · intro y hy
        rw [hone y hy]
        simpa [Kpz.Setting.ph] using hδ₀.le
      · intro y hy
        rw [hs] at hy
        rw [hy,norm_zero]
        exact zero_le_one
    refine (I.local_mass D hc).trans ?_
    have h₁ : δ ≤ ε/(8*(waveMass E e+1)) := hδ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith
  have h₁ : (cyclicLaw ρ e).real s = 0 := by
    have ht : (fun y => ‖coeff D e y‖^2) =ᵐ[(cyclicLaw ρ e).restrict s] fun _ => (1:ℝ) := by
      have hh : ∀ᵐ y ∂cyclicLaw ρ e, coeff D e y = 1 := by
        rw [coeff_mem D (cyclicSpace_generator _ _)]
        exact D.normalized
      filter_upwards [ae_restrict_of_ae hh] with y hy
      simp [hy]
    rwa [integral_congr_ae ht,setIntegral_const,smul_eq_mul,mul_one] at h₀
  have h₂ : cyclicLaw ρ e s = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h₁
  rw [hs] at h₂
  exact (ae_iff.mpr (by simpa using h₂))

section Words

variable {d : ℕ} {F : RowFamily E e d} {α : Type} (a : α → RowIndex d) (u : α → ℝ)

/-- A list of rows acts on the spectrum by the product of the phases. -/
theorem move_coeff (A : Model E F.operators ρ) (D : Transform ρ e) (L : List α) {y : H}
    (hy : y ∈ cyclicSpace ρ e) :
    wordMove (fun i => F.R (a i) (u i)) L y ∈ cyclicSpace ρ e ∧
      ∀ᵐ x ∂cyclicLaw ρ e, coeff D (wordMove (fun i => F.R (a i) (u i)) L y) x =
        (L.map fun i => A.row (a i,u i) x).prod * coeff D y x := by
  induction L generalizing y with
  | nil => exact ⟨hy,ae_of_all _ fun x => by simp [wordMove]⟩
  | cons i L ih =>
    have hr : F.R (a i) (u i) y = ρ (A.row (a i,u i)) y :=
      congrArg (fun T : H →L[ℂ] H => T y) (A.action (a i,u i)).symm
    have hy' : F.R (a i) (u i) y ∈ cyclicSpace ρ e := by
      rw [hr]; exact cyclicSpace_invariant _ _ _ _ hy
    obtain ⟨h₁,h₂⟩ := ih hy'
    refine ⟨h₁,?_⟩
    filter_upwards [h₂,coeff_mul D y (A.row (a i,u i))] with x h₂ h₃
    change coeff D (wordMove (fun i => F.R (a i) (u i)) L (F.R (a i) (u i) y)) x = _
    rw [h₂,hr,h₃,List.map_cons,List.prod_cons]
    ring

/-- The vector of a list is the increment of the product of the phases, divided by the momentum
factor. -/
theorem spin_coeff (A : Model E F.operators ρ) (D : Transform ρ e) (L : List α) :
    wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) L ∈ cyclicSpace ρ e ∧
      ∀ᵐ x ∂cyclicLaw ρ e, A.delta x *
        coeff D (wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) L) x =
          1 - (L.map fun i => A.row (a i,u i) x).prod := by
  induction L with
  | nil =>
    refine ⟨Submodule.zero_mem _,?_⟩
    rw [wordSpin,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (cyclicLaw ρ e)] with x hx
    rw [hx]
    simp
  | cons i L ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have hb := RowFamily.cut_mem A (a i) (u i)
    obtain ⟨h₃,h₄⟩ := move_coeff a u A D L hb
    refine ⟨Submodule.add_mem _ h₃ h₁,?_⟩
    have hg := A.gradient D (b := RowFamily.cut A (a i) (u i)) (i := (a i,u i))
      (F.gradient (a i) (u i))
    rw [wordSpin,map_add]
    filter_upwards [h₂,h₄,hg,Lp.coeFn_add
      (coeff D (wordMove (fun i => F.R (a i) (u i)) L (F.b (a i) (u i))))
      (coeff D (wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) L))]
      with x h₂ h₄ hg h₅
    rw [h₅,Pi.add_apply,mul_add,h₂,h₄,List.map_cons,List.prod_cons,coeff_mem D hb]
    have hg' : 1 - A.row (a i,u i) x = A.delta x * D.transform ⟨F.b (a i) (u i),hb⟩ x := hg
    linear_combination (-(L.map fun i => A.row (a i,u i) x).prod) * hg'

lemma prod_unit {G : α → ℂ} (h : ∀ i, ‖G i‖ = 1) (L : List α) : ‖(L.map G).prod‖ = 1 := by
  induction L with
  | nil => simp
  | cons i L ih => rw [List.map_cons,List.prod_cons,norm_mul,h,ih,one_mul]

lemma conj_prod (G : α → ℂ) (L : List α) :
    (L.map fun i => conj (G i)).prod = conj (L.map G).prod := by
  induction L with
  | nil => simp
  | cons i L ih => rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,map_mul,ih]

lemma unit_gap {z w : ℂ} (hw : ‖w‖ = 1) : ‖w - z‖ = ‖1 - z * conj w‖ := by
  have h : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num
  rw [← h,← sub_mul,norm_mul,Complex.norm_conj,hw,mul_one]

/-- A family of unit phases on the spectrum that gives the action of the rows. -/
structure RowModel (A : Model E F.operators ρ) (G : RowIndex d → X → ℂ → ℂ) : Prop where
  unit : ∀ i x (u : ℝ), ‖G i x u‖ = 1
  measurable : Measurable fun z : X × (RowIndex d × ℝ) => G z.2.1 z.1 z.2.2
  real : ∀ i (u : ℝ), ∀ᵐ x ∂cyclicLaw ρ e, G i x u = A.row (i,u) x

/-- A spectral model serves every family of rows with the same operators. -/
lemma model_transport {F F' : RowFamily E e d} (h : F'.operators = F.operators)
    (A : Model E F.operators ρ) {G : RowIndex d → X → ℂ → ℂ} (hG : RowModel A G) :
    ∃ A' : Model E F'.operators ρ, A'.space = A.space ∧ RowModel A' G := by
  have aux : ∀ R, R = F.operators → ∃ A' : Model E R ρ, A'.space = A.space ∧
      ∀ i, A'.row i = A.row i := by
    rintro _ rfl
    exact ⟨A,rfl,fun _ => rfl⟩
  obtain ⟨A',h₁,h₂⟩ := aux _ h
  exact ⟨A',h₁,hG.unit,hG.measurable,fun i u => by
    simp only [h₂]
    exact hG.real i u⟩

/-- The analytic versions of the phases of the rows. -/
abbrev rowPhase (A : Model E F.operators ρ) (D : Transform ρ e) : RowIndex d → X → ℂ → ℂ :=
  fun i => (RowFamily.extend A D i).F

theorem rowPhase_model (A : Model E F.operators ρ) (D : Transform ρ e) :
    RowModel A (rowPhase A D) := by
  refine ⟨fun i x u => PhaseEnergy.real_unit ((RowFamily.extend A D i).phase x) u,?_,
    fun i u => (RowFamily.extend A D i).real u⟩
  have h : Measurable fun z : RowIndex d × (X × ℝ) => rowPhase A D z.1 z.2.1 z.2.2 := by
    refine measurable_from_prod_countable_right fun i => ?_
    exact (RowFamily.extend A D i).measurable.comp (measurable_fst.prodMk
      (Complex.measurable_ofReal.comp measurable_snd))
  exact h.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- The difference of the vectors of two lists lies in the cyclic space, and the density of its
spectral law is the squared increment of the phase divided by the squared momentum factor. -/
theorem spin_density (A : Model E F.operators ρ) (D : Transform ρ e) (he : ‖e‖ = 1)
    (hc : e ∈ E.core) {G : RowIndex d → X → ℂ → ℂ} (hG : RowModel A G) (L M : List α) {P : X → ℂ}
    (hP : ∀ᵐ x ∂cyclicLaw ρ e, P x = (L.map fun i => G (a i) x (u i)).prod *
      (M.map fun i => conj (G (a i) x (u i))).prod) :
    wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) L -
      wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) M ∈ cyclicSpace ρ e ∧
    ∀ᵐ x ∂cyclicLaw ρ e, ‖coeff D (wordSpin (fun i => F.R (a i) (u i))
      (fun i => F.b (a i) (u i)) L - wordSpin (fun i => F.R (a i) (u i))
        (fun i => F.b (a i) (u i)) M) x‖^2 = ‖1 - P x‖^2 / ‖A.delta x‖^2 := by
  obtain ⟨h₁,h₂⟩ := spin_coeff a u A D L
  obtain ⟨h₃,h₄⟩ := spin_coeff a u A D M
  have hreal (L : List α) : ∀ᵐ x ∂cyclicLaw ρ e, (L.map fun i => A.row (a i,u i) x) =
      L.map fun i => G (a i) x (u i) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      filter_upwards [ih,hG.real (a i) (u i)] with x h₁ h₂
      rw [List.map_cons,List.map_cons,h₁,h₂]
  refine ⟨Submodule.sub_mem _ h₁ h₃,?_⟩
  rw [map_sub]
  filter_upwards [h₂,h₄,hreal L,hreal M,hP,A.momentum_null D he hc,Lp.coeFn_sub
    (coeff D (wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) L))
    (coeff D (wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) M))]
    with x h₂ h₄ hL hM hP hn h₅
  rw [h₅,Pi.sub_apply,eq_div_iff (by positivity),← mul_pow,mul_comm,← norm_mul,mul_sub,h₂,h₄,
    hP,hL,hM,conj_prod,sub_sub_sub_cancel_left]
  rw [unit_gap (prod_unit (fun i => hG.unit (a i) x (u i)) M)]

/-- The squared distance of the vectors of two lists, as a spectral integral. -/
theorem spin_distance (A : Model E F.operators ρ) (D : Transform ρ e) (he : ‖e‖ = 1)
    (hc : e ∈ E.core) {G : RowIndex d → X → ℂ → ℂ} (hG : RowModel A G) (L M : List α) {P : X → ℂ}
    (hP : ∀ᵐ x ∂cyclicLaw ρ e, P x = (L.map fun i => G (a i) x (u i)).prod *
      (M.map fun i => conj (G (a i) x (u i))).prod) :
    Integrable (fun x => ‖1 - P x‖^2 / ‖A.delta x‖^2) (cyclicLaw ρ e) ∧
    ‖wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) L -
      wordSpin (fun i => F.R (a i) (u i)) (fun i => F.b (a i) (u i)) M‖^2 =
        ∫ x, ‖1 - P x‖^2 / ‖A.delta x‖^2 ∂cyclicLaw ρ e := by
  obtain ⟨hm,hd⟩ := spin_density a u A D he hc hG L M hP
  constructor
  · refine Integrable.congr ?_ hd
    exact (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  · rw [← coeff_isometry D hm,L2_norm_sq]
    exact integral_congr_ae hd

end Words

end Joint
end Kpz.ThermalPressure
