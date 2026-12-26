import Kpz.ThermalPressure.JointSample
import Kpz.ThermalPressure.RowSampler
import Kpz.ThermalPressure.BandCut
import Kpz.Profile.PoissonChoice

/-!
# Lists of rows for two times

A phase `exp (iθ)` that is close on average to the damped cosine of a density of rows is also close
to the product of the phases of a single list of rows (`good_lists`). For two such phases, the
increments with the coefficients `1` and `i` have a common vector: it is a combination of the vectors
of four lists (`pair_vector`). The square of the combination contains the sine of the frequency, which
the square of a single increment does not.
-/

noncomputable section

open MeasureTheory Filter Finset Kpz.Profile Kpz.Profile.Cut Kpz.ThermalPressure.Kernel
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile.Scatter
open scoped NNReal InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Joint
open ThermalTransport

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : Equilibrium H} {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}
  [MeasurableSpace X] [BorelSpace X] {d : ℕ}

/-- The phase of a pair of lists: the product over the first list times the conjugate of the product
over the second one. -/
def listPhase (G : RowIndex d → X → ℂ → ℂ) (L M : List (RowIndex d × ℝ)) (x : X) : ℂ :=
  (L.map fun i => G i.1 x i.2).prod*(M.map fun i => conj (G i.1 x i.2)).prod

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
lemma listPhase_measurable {G : RowIndex d → X → ℂ → ℂ}
    (hm : Measurable fun z : X × (RowIndex d × ℝ) => G z.2.1 z.1 z.2.2)
    (L M : List (RowIndex d × ℝ)) : Measurable (listPhase G L M) := by
  have h₁ (i : RowIndex d × ℝ) : Measurable fun x => G i.1 x i.2 :=
    hm.comp (measurable_id.prodMk (measurable_const (a := i)))
  have h₂ {f : RowIndex d × ℝ → X → ℂ} (hf : ∀ i, Measurable (f i)) (L : List (RowIndex d × ℝ)) :
      Measurable fun x => (L.map fun i => f i x).prod := by
    induction L with
    | nil => simp
    | cons i L ih => simp only [List.map_cons,List.prod_cons]; exact (hf i).mul ih
  exact (h₂ h₁ L).mul (h₂ (f := fun i x => conj (G i.1 x i.2))
    (fun i => Complex.continuous_conj.measurable.comp (h₁ i)) M)

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma listPhase_unit {G : RowIndex d → X → ℂ → ℂ} (hu : ∀ i x (u : ℝ), ‖G i x u‖ = 1)
    (L M : List (RowIndex d × ℝ)) (x : X) : ‖listPhase G L M x‖ = 1 := by
  rw [listPhase,norm_mul,prod_unit (fun i : RowIndex d × ℝ => hu i.1 x i.2),
    prod_unit (fun i : RowIndex d × ℝ => by rw [Complex.norm_conj]; exact hu i.1 x i.2),one_mul]

/-- **A good pair of lists.** The rows of the lists belong to the support of the density `b`. -/
theorem good_lists {μ : Measure X} [IsFiniteMeasure μ] {G : RowIndex d → X → ℂ → ℂ}
    (hu : ∀ i x (u : ℝ), ‖G i x u‖ = 1)
    (hm : Measurable fun z : X × (RowIndex d × ℝ) => G z.2.1 z.1 z.2.2)
    {b : RowIndex d × ℝ → ℝ} (hbm : Measurable b) (hbi : Integrable b (rowMeasure d))
    (hne : Nonempty (RowIndex d)) {θ W V : X → ℝ}
    (hθ : Measurable θ) (hW : Measurable W) (hW₀ : ∀ w, 0 ≤ W w) (hW₁ : ∀ w, W w ≤ 1)
    (hV : Measurable V) (hV₀ : ∀ w, 0 ≤ V w) (hV₁ : ∀ w, V w ≤ 1) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (p : ℕ)
    (h₁ : 2*∫ w, W w*(1 - Real.exp (-RowSum.lossOf G b w)*
      Real.cos (θ w - RowSum.phaseOf G b w)) ∂μ ≤ a₁)
    (h₂ : 2*∫ w, V w*(1 - Real.exp (-RowSum.lossOf G b w)*
      Real.cos (θ w - RowSum.phaseOf G b w)) ∂μ ≤ a₂) :
    ∃ L M : List (RowIndex d × ℝ), (∀ i ∈ L, b i ≠ 0) ∧ (∀ i ∈ M, b i ≠ 0) ∧
      (1+(L.length+M.length:ℝ))^p ≤ 3*(momentConstant p*(1+(RowSum.intensity b:ℝ))^p) ∧
      ∫ w, W w*‖Complex.exp (θ w*Complex.I) - listPhase G L M w‖^2 ∂μ ≤ 3*a₁ ∧
      ∫ w, V w*‖Complex.exp (θ w*Complex.I) - listPhase G L M w‖^2 ∂μ ≤ 3*a₂ := by
  obtain ⟨ν,hν,hs⟩ := RowSum.sampler_exists hbm hbi hne
  obtain ⟨F,hF⟩ : ∃ F, F = RowSum.field G (RowSum.marked b) (RowSum.markRow b) Prod.snd := ⟨_,rfl⟩
  have hFm : Measurable (Function.uncurry F) := by
    rw [hF]
    exact RowSum.field_measurable hm (RowSum.marked_measurable hbm)
      (RowSum.markRow_measurable hbm) measurable_snd
  have hFu (w y) : ‖F w y‖ = 1 := by rw [hF]; exact RowSum.field_unit hu _ _ _ _ _
  have hexp (w : X) : poissonPhase (RowSum.intensity b) ν (F w) = RowSum.phaseOf G b w ∧
      poissonLoss (RowSum.intensity b) ν (F w) = RowSum.lossOf G b w := by
    rw [hF]
    exact RowSum.sampled_exponent (b := fun i u => b (i,u)) hu hm (RowSum.marked_measurable hbm)
      (RowSum.markRow_measurable hbm) measurable_snd hbi hs w
  obtain ⟨s,e₁,e₂,e₃⟩ := good_sample (μ := μ) (RowSum.intensity b) ν hFm hFu hθ hW hW₀ hW₁ hV hV₀
    hV₁ ha₁ ha₂ p (by simpa only [(hexp _).1,(hexp _).2] using h₁)
    (by simpa only [(hexp _).1,(hexp _).2] using h₂)
  obtain ⟨π,hπ⟩ : ∃ π : Fin s.1 → RowIndex d × ℝ, π = fun j => s.2 j.val := ⟨_,rfl⟩
  have hprod (w : X) : sampleProduct (F w) s = listPhase G
      ((positiveList (RowSum.marked b) (RowSum.plus b) s).map π)
      ((negativeList (RowSum.marked b) (RowSum.plus b) s).map π) w := by
    rw [hF,sampled_lists (v := Prod.snd) (fun y _ => RowSum.markRow_plus y) w,listPhase,
      List.map_map,List.map_map,hπ]
    rfl
  simp only [hprod] at e₁ e₂
  refine ⟨_,_,fun i hi => ?_,fun i hi => ?_,?_,e₁,e₂⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [hπ]; exact (mem_positiveList.mp hj).1
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [hπ]; exact (mem_negativeList.mp hj).1
  · refine le_trans ?_ e₃
    rw [List.length_map,List.length_map]
    have h₃ : ((positiveList (RowSum.marked b) (RowSum.plus b) s).length +
        (negativeList (RowSum.marked b) (RowSum.plus b) s).length : ℝ) ≤ s.1 := by
      exact_mod_cast signedLists_size _ _ s
    exact pow_le_pow_left₀ (by positivity) (by linarith) p

/-- The four lists of the vector for two pairs of lists. -/
def pairList (L₁ M₁ L₂ M₂ : List (RowIndex d × ℝ)) : Fin 4 → List (RowIndex d × ℝ) :=
  ![L₁++M₂,M₁++M₂,L₂++M₁,M₂++M₁]

/-- The coefficients of the four lists. -/
def pairWeight : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

lemma pairWeight_norm (j : Fin 4) : ‖pairWeight j‖ ≤ 1 := by
  fin_cases j <;> simp [pairWeight]

lemma mem_pairList {L₁ M₁ L₂ M₂ : List (RowIndex d × ℝ)} {j : Fin 4} {i : RowIndex d × ℝ}
    (h : i ∈ pairList L₁ M₁ L₂ M₂ j) : i ∈ L₁ ∨ i ∈ M₁ ∨ i ∈ L₂ ∨ i ∈ M₂ := by
  fin_cases j <;> simp only [pairList] at h <;> rcases List.mem_append.mp h with h | h <;> tauto

lemma pairList_length (L₁ M₁ L₂ M₂ : List (RowIndex d × ℝ)) (j : Fin 4) :
    (pairList L₁ M₁ L₂ M₂ j).length ≤ (L₁.length+M₁.length) + (L₂.length+M₂.length) := by
  fin_cases j <;> simp only [pairList] <;> simp <;> omega

/-- **The vector for two times.** Its increment is the combination of the two increments of the
phases with the coefficients `1` and `i`, up to a common phase. -/
theorem pair_vector {F : RowFamily E e d} (A : Model E F.operators ρ) (D : Transform ρ e)
    {G : RowIndex d → X → ℂ → ℂ} (hG : RowModel A G) (L₁ M₁ L₂ M₂ : List (RowIndex d × ℝ)) :
    (∑ j, pairWeight j • wordSpin (fun i => F.R i.1 i.2) (fun i => F.b i.1 i.2)
      (pairList L₁ M₁ L₂ M₂ j)) ∈ cyclicSpace ρ e ∧
    ∀ᵐ x ∂cyclicLaw ρ e, ‖A.delta x*coeff D (∑ j, pairWeight j •
      wordSpin (fun i => F.R i.1 i.2) (fun i => F.b i.1 i.2) (pairList L₁ M₁ L₂ M₂ j)) x‖ =
        ‖(1 - listPhase G L₁ M₁ x) + Complex.I*(1 - listPhase G L₂ M₂ x)‖ := by
  obtain ⟨w,hw⟩ : ∃ w : List (RowIndex d × ℝ) → H, w = fun L =>
    wordSpin (fun i => F.R i.1 i.2) (fun i => F.b i.1 i.2) L := ⟨_,rfl⟩
  have hreal (L : List (RowIndex d × ℝ)) : ∀ᵐ x ∂cyclicLaw ρ e,
      (L.map fun i => A.row (i.1,i.2) x) = L.map fun i => G i.1 x i.2 := by
    induction L with
    | nil => simp
    | cons i L ih =>
      filter_upwards [ih,hG.real i.1 i.2] with x h₁ h₂
      rw [List.map_cons,List.map_cons,h₁,h₂]
  have h (L : List (RowIndex d × ℝ)) : w L ∈ cyclicSpace ρ e ∧ ∀ᵐ x ∂cyclicLaw ρ e,
      A.delta x*coeff D (w L) x = 1 - (L.map fun i => G i.1 x i.2).prod := by
    rw [hw]
    obtain ⟨h₁,h₂⟩ := spin_coeff (F := F) Prod.fst Prod.snd A D L
    refine ⟨h₁,?_⟩
    filter_upwards [h₂,hreal L] with x h₂ h₃
    rw [← h₃]; exact h₂
  have hsum : (∑ j, pairWeight j • wordSpin (fun i => F.R i.1 i.2) (fun i => F.b i.1 i.2)
      (pairList L₁ M₁ L₂ M₂ j)) = ((w (L₁++M₂) - w (M₁++M₂)) + Complex.I • w (L₂++M₁)) -
        Complex.I • w (M₂++M₁) := by
    rw [hw,Fin.sum_univ_four]
    simp only [pairWeight,pairList,Matrix.cons_val,one_smul,neg_smul]
    abel
  rw [hsum]
  refine ⟨Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (h _).1 (h _).1)
    (Submodule.smul_mem _ _ (h _).1)) (Submodule.smul_mem _ _ (h _).1),?_⟩
  rw [map_sub,map_add,map_sub,map_smul,map_smul]
  filter_upwards [(h (L₁++M₂)).2,(h (M₁++M₂)).2,(h (L₂++M₁)).2,(h (M₂++M₁)).2,
    Lp.coeFn_sub ((coeff D (w (L₁++M₂)) - coeff D (w (M₁++M₂))) + Complex.I • coeff D (w (L₂++M₁)))
      (Complex.I • coeff D (w (M₂++M₁))),
    Lp.coeFn_add (coeff D (w (L₁++M₂)) - coeff D (w (M₁++M₂)))
      (Complex.I • coeff D (w (L₂++M₁))),
    Lp.coeFn_sub (coeff D (w (L₁++M₂))) (coeff D (w (M₁++M₂))),
    Lp.coeFn_smul Complex.I (coeff D (w (L₂++M₁))),
    Lp.coeFn_smul Complex.I (coeff D (w (M₂++M₁)))] with x a₁ a₂ a₃ a₄ c₁ c₂ c₃ c₄ c₅
  obtain ⟨P,hP⟩ : ∃ P : List (RowIndex d × ℝ) → ℂ, P = fun L => (L.map fun i => G i.1 x i.2).prod :=
    ⟨_,rfl⟩
  have happ (L M) : ((L++M).map fun i => G i.1 x i.2).prod = P L*P M := by
    rw [hP,List.map_append,List.prod_append]
  have hunit (L) : ‖P L‖ = 1 := by
    rw [hP]; exact prod_unit (fun i : RowIndex d × ℝ => hG.unit i.1 x i.2) L
  have hstar (L) : P L*conj (P L) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hunit]; norm_num
  have hphase (L M) : listPhase G L M x = P L*conj (P M) := by
    rw [hP,listPhase,conj_prod]
  rw [happ] at a₁ a₂ a₃ a₄
  rw [c₁,Pi.sub_apply,c₂,Pi.add_apply,c₃,Pi.sub_apply,c₄,c₅,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,hphase,hphase]
  have h₁ : A.delta x*(coeff D (w (L₁++M₂)) x - coeff D (w (M₁++M₂)) x +
      Complex.I*coeff D (w (L₂++M₁)) x - Complex.I*coeff D (w (M₂++M₁)) x) =
      P M₁*P M₂*((1 - P L₁*conj (P M₁)) + Complex.I*(1 - P L₂*conj (P M₂))) := by
    linear_combination a₁ - a₂ + Complex.I*a₃ - Complex.I*a₄ + P L₁*P M₂*hstar M₁ +
      Complex.I*P L₂*P M₁*hstar M₂
  rw [h₁,norm_mul,norm_mul,hunit,hunit,one_mul,one_mul]

/-- The change of a weighted square, with a parameter that balances the two parts of the error. -/
theorem square_change {μ : Measure X} [IsFiniteMeasure μ] {W : X → ℝ} (hW : Measurable W)
    (hW₀ : ∀ w, 0 ≤ W w) (hW₁ : ∀ w, W w ≤ 1) {τ₁ τ₂ P₁ P₂ : X → ℂ} (h₁ : Measurable τ₁)
    (h₂ : Measurable τ₂) (h₃ : Measurable P₁) (h₄ : Measurable P₂) (u₁ : ∀ x, ‖τ₁ x‖ = 1)
    (u₂ : ∀ x, ‖τ₂ x‖ = 1) (u₃ : ∀ x, ‖P₁ x‖ = 1) (u₄ : ∀ x, ‖P₂ x‖ = 1) {ε s : ℝ} (hs : 0 < s)
    (e₁ : ∫ x, W x*‖τ₁ x - P₁ x‖^2 ∂μ ≤ ε) (e₂ : ∫ x, W x*‖τ₂ x - P₂ x‖^2 ∂μ ≤ ε) :
    |∫ x, W x*‖(1 - τ₁ x) + Complex.I*(1 - τ₂ x)‖^2 ∂μ -
      ∫ x, W x*‖(1 - P₁ x) + Complex.I*(1 - P₂ x)‖^2 ∂μ| ≤
        (1+s)*(4*ε) + (∫ x, W x*‖(1 - τ₁ x) + Complex.I*(1 - τ₂ x)‖^2 ∂μ)/s := by
  have hint {f : X → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 4) :
      Integrable (fun x => W x*‖f x‖^2) μ := by
    refine (integrable_const (16:ℝ)).mono' (hW.mul (hf.norm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hW₀ x) (sq_nonneg _))]
    calc _ ≤ 1*(4:ℝ)^2 := mul_le_mul (hW₁ x) (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
          (sq_nonneg _) zero_le_one
      _ = _ := by norm_num
  have hd {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a - b‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [ha,hb]; norm_num)
  have hpair {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ‖(1 - a) + Complex.I*(1 - b)‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    linarith [hd norm_one ha,hd norm_one hb]
  have i₁ := hint (h₁.sub h₃) fun x => (hd (u₁ x) (u₃ x)).trans (by norm_num)
  have i₂ := hint (h₂.sub h₄) fun x => (hd (u₂ x) (u₄ x)).trans (by norm_num)
  have i₃ : Integrable (fun x => W x*‖(1 - τ₁ x) + Complex.I*(1 - τ₂ x)‖^2) μ :=
    hint ((measurable_const.sub h₁).add ((measurable_const.sub h₂).const_mul Complex.I))
      fun x => hpair (u₁ x) (u₂ x)
  have i₄ : Integrable (fun x => W x*‖(1 - P₁ x) + Complex.I*(1 - P₂ x)‖^2) μ :=
    hint ((measurable_const.sub h₃).add ((measurable_const.sub h₄).const_mul Complex.I))
      fun x => hpair (u₃ x) (u₄ x)
  simp only [Pi.sub_apply] at i₁ i₂
  rw [← integral_sub i₃ i₄]
  have hdom := (((i₁.add i₂).const_mul (2*(1+s))).add (i₃.div_const s))
  refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hdom (ae_of_all _ fun x => ?_))).trans ?_
  · obtain ⟨f,hf⟩ : ∃ f, f = (1 - τ₁ x) + Complex.I*(1 - τ₂ x) := ⟨_,rfl⟩
    obtain ⟨g,hg⟩ : ∃ g, g = (1 - P₁ x) + Complex.I*(1 - P₂ x) := ⟨_,rfl⟩
    obtain ⟨a,ha⟩ : ∃ a, a = ‖τ₁ x - P₁ x‖ := ⟨_,rfl⟩
    obtain ⟨b,hb⟩ : ∃ b, b = ‖τ₂ x - P₂ x‖ := ⟨_,rfl⟩
    have h₅ : ‖f - g‖ ≤ a+b := by
      have h₆ : f - g = -(τ₁ x - P₁ x) + Complex.I*(-(τ₂ x - P₂ x)) := by rw [hf,hg]; ring
      rw [h₆,ha,hb]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_I,one_mul,norm_neg,norm_neg]
    have h₆ : |‖f‖^2 - ‖g‖^2| ≤ 2*(1+s)*(a^2+b^2) + ‖f‖^2/s := by
      have h₇ := abs_le.mp (abs_norm_sub_norm_le f g)
      have h₈ : |‖f‖^2 - ‖g‖^2| ≤ ‖f - g‖*(2*‖f‖+‖f - g‖) := by
        rw [show ‖f‖^2 - ‖g‖^2 = (‖f‖-‖g‖)*(‖f‖+‖g‖) by ring,abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ ‖f‖+‖g‖)]
        exact mul_le_mul (abs_norm_sub_norm_le f g) (by linarith [h₇.1]) (by positivity)
          (norm_nonneg _)
      have h₉ : ‖f - g‖*(2*‖f‖+‖f - g‖) ≤ (1+s)*‖f - g‖^2 + ‖f‖^2/s := by
        have h₁₀ : 0 ≤ (s*‖f - g‖ - ‖f‖)^2/s := by positivity
        have h₁₁ : (s*‖f - g‖ - ‖f‖)^2/s = s*‖f - g‖^2 - 2*‖f - g‖*‖f‖ + ‖f‖^2/s := by
          field_simp; ring
        linarith
      have h₁₀ : ‖f - g‖^2 ≤ 2*(a^2+b^2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h₅ 2).trans ?_
        linarith [sq_nonneg (a-b),show (a+b)^2 = 2*(a^2+b^2) - (a-b)^2 by ring]
      calc _ ≤ (1+s)*‖f - g‖^2 + ‖f‖^2/s := h₈.trans h₉
        _ ≤ (1+s)*(2*(a^2+b^2)) + ‖f‖^2/s := by gcongr
        _ = _ := by ring
    change |W x*‖(1 - τ₁ x) + Complex.I*(1 - τ₂ x)‖^2 -
      W x*‖(1 - P₁ x) + Complex.I*(1 - P₂ x)‖^2| ≤ 2*(1+s)*(W x*‖τ₁ x - P₁ x‖^2 +
        W x*‖τ₂ x - P₂ x‖^2) + W x*‖(1 - τ₁ x) + Complex.I*(1 - τ₂ x)‖^2/s
    rw [← hf,← hg,← ha,← hb,← mul_sub,abs_mul,abs_of_nonneg (hW₀ x)]
    calc _ ≤ W x*(2*(1+s)*(a^2+b^2) + ‖f‖^2/s) := mul_le_mul_of_nonneg_left h₆ (hW₀ x)
      _ = _ := by ring
  · rw [integral_add' ((i₁.add i₂).const_mul _) (i₃.div_const s),integral_const_mul,
      integral_add' i₁ i₂,integral_div]
    refine add_le_add ?_ le_rfl
    calc _ ≤ 2*(1+s)*(ε+ε) := by gcongr
      _ = _ := by ring

end Kpz.ThermalPressure.Joint
