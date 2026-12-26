import Kpz.ThermalPressure.OriginRemainder
import Kpz.ThermalPressure.JointPhase
import Kpz.ThermalPressure.JointCyclic
import Kpz.ThermalPressure.PhaseDifference
import Kpz.ThermalPressure.PhaseCharge
import Kpz.Profile.WaveCyclicAction

/-!
# The frequencies of the conserved charges

In the joint spectral representation a row is multiplication by a phase `exp (i θ(u))`, so its
Taylor coefficients in the rapidity satisfy the product rule for this exponential. The
coefficients of the row on a local vector satisfy the same recursion with the conserved charges
in place of the derivatives of the phase. By induction the charge of order `j` is therefore
multiplication by `i θ^(j+1)(0)`, and the frequency of a flow is the corresponding combination
of derivatives of the phase at zero rapidity.
-/

noncomputable section

open Filter MeasureTheory Finset Kpz.Profile Kpz.Profile.Cut Kpz.ThermalHierarchy
open Kpz.ThermalTransport Kpz.ThermalPressure.Origin
open scoped Topology ComplexConjugate InnerProductSpace ContDiff ENNReal

namespace Kpz.ThermalPressure.Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H} [MeasurableSpace X] [BorelSpace X]

/-- A vector of the cyclic space whose transform is the function `a`. -/
def HasSymbol (D : Transform ρ e) (v : H) (a : X → ℂ) : Prop :=
  ∃ hv : v ∈ cyclicSpace ρ e, D.transform ⟨v,hv⟩ =ᵐ[cyclicLaw ρ e] a

namespace HasSymbol

variable {D : Transform ρ e} {v w : H} {a b : X → ℂ}

lemma congr (h : HasSymbol D v a) (hab : a =ᵐ[cyclicLaw ρ e] b) : HasSymbol D v b :=
  ⟨h.1,h.2.trans hab⟩

lemma unique (h : HasSymbol D v a) (h' : HasSymbol D v b) : a =ᵐ[cyclicLaw ρ e] b :=
  h.2.symm.trans h'.2

lemma generator (D : Transform ρ e) : HasSymbol D e 1 :=
  ⟨cyclicSpace_generator ρ e,D.normalized⟩

lemma zero (D : Transform ρ e) : HasSymbol D 0 0 := by
  refine ⟨Submodule.zero_mem _,?_⟩
  have : (⟨0,Submodule.zero_mem _⟩ : cyclicSpace ρ e) = 0 := rfl
  rw [this,map_zero]
  exact Lp.coeFn_zero ℂ 2 (cyclicLaw ρ e)

lemma add (h : HasSymbol D v a) (h' : HasSymbol D w b) : HasSymbol D (v+w) (a+b) := by
  obtain ⟨hv,ha⟩ := h
  obtain ⟨hw,hb⟩ := h'
  refine ⟨Submodule.add_mem _ hv hw,?_⟩
  have : (⟨v+w,Submodule.add_mem _ hv hw⟩ : cyclicSpace ρ e) = ⟨v,hv⟩ + ⟨w,hw⟩ := rfl
  rw [this,map_add]
  exact (Lp.coeFn_add _ _).trans (ha.add hb)

lemma smul (h : HasSymbol D v a) (z : ℂ) : HasSymbol D (z • v) (z • a) := by
  obtain ⟨hv,ha⟩ := h
  refine ⟨Submodule.smul_mem _ z hv,?_⟩
  have : (⟨z • v,Submodule.smul_mem _ z hv⟩ : cyclicSpace ρ e) = z • ⟨v,hv⟩ := rfl
  rw [this,map_smul]
  exact (Lp.coeFn_smul _ _).trans (ha.const_smul z)

lemma real_smul (h : HasSymbol D v a) (z : ℝ) : HasSymbol D (z • v) (z • a) := by
  have h₁ := h.smul (z:ℂ)
  rw [Complex.coe_smul] at h₁
  refine h₁.congr (.of_forall fun x => ?_)
  simp only [Pi.smul_apply,Complex.coe_smul]

lemma sub (h : HasSymbol D v a) (h' : HasSymbol D w b) : HasSymbol D (v-w) (a-b) := by
  have h₁ := h.add (h'.smul (-1))
  rw [neg_one_smul,← sub_eq_add_neg] at h₁
  refine h₁.congr (.of_forall fun x => ?_)
  simp [sub_eq_add_neg]

lemma sum {ι : Type*} {s : Finset ι} {v : ι → H} {a : ι → X → ℂ}
    (h : ∀ i ∈ s, HasSymbol D (v i) (a i)) :
    HasSymbol D (∑ i ∈ s, v i) (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero D
  | insert i s hi ih =>
    have h₁ := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi]
    refine h₁.congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply,sum_insert hi]

/-- A multiplier acts on the transform. -/
lemma action (h : HasSymbol D v a) (f : C(X,ℂ)) : HasSymbol D (ρ f v) (fun x => f x * a x) := by
  obtain ⟨hv,ha⟩ := h
  refine ⟨cyclicSpace_invariant ρ e f _ hv,?_⟩
  have h₁ := D.action (f := f) (F := f) f.continuous.measurable .rfl ⟨v,hv⟩
  filter_upwards [h₁,ha] with x hx hx'
  rw [hx,hx']

/-- A limit of vectors whose symbols converge pointwise. -/
lemma limit {v : ℕ → H} {V : H} {a : ℕ → X → ℂ} {b : X → ℂ} (h : ∀ n, HasSymbol D (v n) (a n))
    (hv : Tendsto v atTop (𝓝 V))
    (ha : ∀ᵐ x ∂cyclicLaw ρ e, Tendsto (fun n => a n x) atTop (𝓝 (b x))) : HasSymbol D V b := by
  have hV : V ∈ cyclicSpace ρ e :=
    (cyclicSpace_closed ρ e).mem_of_tendsto hv (.of_forall fun n => (h n).1)
  refine ⟨hV,?_⟩
  have h₁ : Tendsto (fun n => (⟨v n,(h n).1⟩ : cyclicSpace ρ e)) atTop (𝓝 ⟨V,hV⟩) :=
    tendsto_subtype_rng.mpr hv
  have h₂ := D.transform.continuous.continuousAt.tendsto.comp h₁
  obtain ⟨φ,hφ,hc⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  filter_upwards [hc,ha,ae_all_iff.mpr fun n => (h n).2] with x hx hx' hn
  refine tendsto_nhds_unique hx ((hx'.comp hφ.tendsto_atTop).congr fun j => ?_)
  exact (hn (φ j)).symm

end HasSymbol

/-! ### The coefficients of a multiplier -/

section Coefficients

/-- A Taylor polynomial of lower degree, with an error of the corresponding order. -/
lemma taylor_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {w : ℕ → E}
    {K k : ℕ} (hk : k ≤ K) {C u₀ : ℝ} (hC : 0 ≤ C) (hu₀ : u₀ ≤ 1)
    (h : ∀ u : ℝ, |u| ≤ u₀ → ‖f u - taylorSum K w u‖ ≤ C*|u|^(K+1)) :
    ∀ u : ℝ, |u| ≤ u₀ → ‖f u - taylorSum k w u‖ ≤ (C + ∑ j ∈ range (K+1), ‖w j‖)*|u|^(k+1) := by
  intro u hu
  have hu₁ : |u| ≤ 1 := hu.trans hu₀
  have h₁ : taylorSum K w u = taylorSum k w u +
      ∑ j ∈ (range (K+1)).filter (fun j => ¬ j < k+1), (u^j/(j.factorial:ℝ)) • w j := by
    unfold taylorSum
    rw [← sum_filter_add_sum_filter_not (range (K+1)) (fun j => j < k+1)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter,mem_range]
    omega
  have h₂ : ‖∑ j ∈ (range (K+1)).filter (fun j => ¬ j < k+1), (u^j/(j.factorial:ℝ)) • w j‖ ≤
      (∑ j ∈ range (K+1), ‖w j‖)*|u|^(k+1) := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun j _ _ => by positivity)
    have hj' : k + 1 ≤ j := by have := (mem_filter.mp hj).2; omega
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h₃ : (1:ℝ) ≤ j.factorial := by exact_mod_cast j.factorial_pos
    exact (div_le_self (by positivity) h₃).trans (pow_le_pow_of_le_one (abs_nonneg u) hu₁ hj')
  have h₃ : |u|^(K+1) ≤ |u|^(k+1) := pow_le_pow_of_le_one (abs_nonneg u) hu₁ (by omega)
  calc
    _ = ‖(f u - taylorSum K w u) + (taylorSum K w u - taylorSum k w u)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ C*|u|^(K+1) + (∑ j ∈ range (K+1), ‖w j‖)*|u|^(k+1) := by
      refine (norm_add_le _ _).trans (add_le_add (h u hu) ?_)
      rw [h₁,add_sub_cancel_left]
      exact h₂
    _ ≤ C*|u|^(k+1) + (∑ j ∈ range (K+1), ‖w j‖)*|u|^(k+1) := by gcongr
    _ = _ := by ring

/-- The last coefficient is the limit of the rescaled remainder of the lower ones. -/
lemma coefficient_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {w : ℕ → E} {k : ℕ} {C u₀ : ℝ} (hu₀ : 0 < u₀)
    (h : ∀ u : ℝ, |u| ≤ u₀ → ‖f u - taylorSum k w u‖ ≤ C*|u|^(k+1)) :
    Tendsto (fun n : ℕ => ((k.factorial:ℝ)/(u₀/((n:ℝ)+1))^k) •
      (f (u₀/((n:ℝ)+1)) - ∑ j ∈ range k, ((u₀/((n:ℝ)+1))^j/(j.factorial:ℝ)) • w j))
        atTop (𝓝 (w k)) := by
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hu (n : ℕ) : 0 < u₀/((n:ℝ)+1) := by positivity
  have hu' (n : ℕ) : u₀/((n:ℝ)+1) ≤ u₀ := div_le_self hu₀.le (by linarith [n.cast_nonneg (α := ℝ)])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => (k.factorial:ℝ)*C*(u₀/((n:ℝ)+1))) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => u₀/((n:ℝ)+1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u₀
      rw [mul_zero] at this
      exact this.congr fun n => by rw [mul_one_div]
    simpa using h₁.const_mul ((k.factorial:ℝ)*C)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  obtain ⟨u,hu₁⟩ : ∃ u, u = u₀/((n:ℝ)+1) := ⟨_,rfl⟩
  have hu₂ : 0 < u := hu₁ ▸ hu n
  have hu₃ : u ≤ u₀ := hu₁ ▸ hu' n
  rw [← hu₁]
  have h₁ := h u (by rwa [abs_of_pos hu₂])
  have h₂ : ((k.factorial:ℝ)/u^k) • (f u - ∑ j ∈ range k, (u^j/(j.factorial:ℝ)) • w j) - w k =
      ((k.factorial:ℝ)/u^k) • (f u - taylorSum k w u) := by
    unfold taylorSum
    rw [sum_range_succ,← sub_sub,smul_sub _ _ ((u^k/(k.factorial:ℝ)) • w k),smul_smul]
    have : (k.factorial:ℝ)/u^k*(u^k/k.factorial) = 1 := by field_simp
    rw [this,one_smul]
  rw [h₂,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [abs_of_pos hu₂] at h₁
  calc
    _ ≤ (k.factorial:ℝ)/u^k*(C*u^(k+1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end Coefficients

/-- **The Taylor coefficients of a multiplier.** If a family of multipliers applied to a vector
has a Taylor expansion in the Hilbert space, its coefficients are the derivatives of the
multiplier times the vector. -/
theorem jet_symbol {D : Transform ρ e} {f : ℝ → C(X,ℂ)} {Φ : X → ℝ → ℂ}
    (hΦ : ∀ x, ContDiff ℝ ∞ (Φ x)) (hf : ∀ u, ∀ᵐ x ∂cyclicLaw ρ e, Φ x u = f u x)
    {v : H} {a : X → ℂ} (hv : HasSymbol D v a) {w : ℕ → H} {K : ℕ} {C u₀ : ℝ} (hC : 0 ≤ C)
    (hu₀ : 0 < u₀) (h : ∀ u : ℝ, |u| ≤ u₀ → ‖ρ (f u) v - taylorSum K w u‖ ≤ C*|u|^(K+1))
    (k : ℕ) (hk : k ≤ K) : HasSymbol D (w k) (fun x => iteratedDeriv k (Φ x) 0 * a x) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain ⟨u₁,hu₁⟩ : ∃ u₁, u₁ = min u₀ 1 := ⟨_,rfl⟩
  have hu₁₀ : 0 < u₁ := by rw [hu₁]; exact lt_min hu₀ one_pos
  have hu₁₁ : u₁ ≤ 1 := by rw [hu₁]; exact min_le_right _ _
  have hu₁₂ : u₁ ≤ u₀ := by rw [hu₁]; exact min_le_left _ _
  have h₁ := coefficient_limit hu₁₀ (taylor_lower hk hC hu₁₁ fun u hu => h u (hu.trans hu₁₂))
  have hx (x : X) : ∃ B : ℝ, ∀ u : ℝ, |u| ≤ u₁ →
      ‖Φ x u - taylorSum k (fun j => iteratedDeriv j (Φ x) 0) u‖ ≤ B*|u|^(k+1) := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℝ) 1).exists_bound_of_continuousOn
      (iterated_smooth (hΦ x) (k+1)).continuous.continuousOn
    exact ⟨B,fun u hu => taylor_remainder k (hΦ x) (fun v hv => hB v (by simpa using hv))
      (hu.trans hu₁₁)⟩
  refine HasSymbol.limit (a := fun (n : ℕ) x => ((k.factorial:ℝ)/(u₁/((n:ℝ)+1))^k) •
      (f (u₁/((n:ℝ)+1)) x * a x - ∑ j ∈ range k,
        ((u₁/((n:ℝ)+1))^j/(j.factorial:ℝ)) • (iteratedDeriv j (Φ x) 0 * a x))) (fun n => ?_) h₁ ?_
  · exact ((hv.action _).sub (HasSymbol.sum fun j hj =>
      (ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega)).real_smul _)).real_smul _
  · filter_upwards [ae_all_iff.mpr fun n : ℕ => hf (u₁/((n:ℝ)+1))] with x hx'
    obtain ⟨B,hB⟩ := hx x
    have h₂ := (coefficient_limit hu₁₀ hB).mul_const (a x)
    refine h₂.congr fun n => ?_
    rw [← hx' n,smul_mul_assoc,sub_mul,sum_mul]
    simp only [smul_mul_assoc]

/-! ### Derivatives of a phase -/

section Phase

variable {F : X → ℂ → ℂ} {x : X}

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma phase_smooth (hφ : PhasePath (F x)) : ContDiff ℝ ∞ (fun y : ℝ => F x y) := by
  rw [show (fun y : ℝ => F x y) = _ from funext fun y => realPhase_exp hφ y]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (realPhase_smooth hφ))).cexp

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The product rule for the derivatives of the exponential of a phase. -/
theorem phase_leibniz (hφ : PhasePath (F x)) (n : ℕ) :
    iteratedDeriv (n+1) (fun y : ℝ => F x y) 0 = ∑ i ∈ range (n+1),
      (n.choose i : ℂ) * (iteratedDeriv i (fun y : ℝ => F x y) 0 *
        (Complex.I * (iteratedDeriv (n-i+1) (realPhase F x) 0 : ℝ))) := by
  have hs : ContDiff ℝ ∞ (realPhase F x) := realPhase_smooth hφ
  have he (y : ℝ) : F x y = Complex.exp (Complex.I * (realPhase F x y : ℂ)) := realPhase_exp hφ y
  have hd : deriv (fun y : ℝ => F x y) =
      fun y : ℝ => F x y * (Complex.I * (deriv (realPhase F x) y : ℝ)) := by
    funext y
    have h₁ : HasDerivAt (realPhase F x) (deriv (realPhase F x) y) y :=
      (hs.differentiable (by simp) y).hasDerivAt
    have h₂ := (h₁.ofReal_comp.const_mul Complex.I).cexp
    rw [show (fun y : ℝ => F x y) = _ from funext he,h₂.deriv,he]
  have h₁ := iterated_smooth hs 1
  rw [iteratedDeriv_one] at h₁
  have hd' : ContDiff ℝ ∞ (fun y : ℝ => Complex.I * (deriv (realPhase F x) y : ℝ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₁)
  rw [iteratedDeriv_succ',hd,iteratedDeriv_fun_mul
    ((contDiff_infty.mp (phase_smooth hφ) n).contDiffAt) ((contDiff_infty.mp hd' n).contDiffAt)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  congr 2
  let A : ℝ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℝ Complex.I) ∘ₗ Complex.ofRealCLM.toLinearMap
  have h₂ := iterated_map A h₁ (n-i) 0
  refine h₂.trans ?_
  rw [← iteratedDeriv_succ']
  rfl

end Phase

/-! ### The charges and the flows -/

section Charges

variable {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H} {r : ℝ → ι}
  {b : ℝ → cyclicSpace ρ e} {A : Model E R ρ} {D : Transform ρ e}

/-- **The symbols of the conserved charges.** Suppose the coefficients `J k a` of the Taylor
polynomials of a row on the vectors `V a` satisfy the recursion of an exponential with the
derivations `δ j` in place of the derivatives of its exponent. On the cyclic vector the
derivation `δ j` is then multiplication by `i θ^(j+1)(0)`, where `θ` is the phase of the
row. -/
theorem Continuation.charge (C : Continuation A D r b) {L : Type*} {V : L → H} {J : ℕ → L → H}
    {δ : ℕ → L → L} {K : ℕ} (hzero : ∀ a, J 0 a = R (r 0) (V a))
    (hsucc : ∀ k < K, ∀ a, J (k+1) a =
      ∑ i ∈ range (k+1), (k.choose i : ℂ) • J i (δ (k-i) a))
    (hjet : ∀ a, ∃ B u₀ : ℝ, 0 ≤ B ∧ 0 < u₀ ∧ ∀ u : ℝ, |u| ≤ u₀ →
      ‖R (r u) (V a) - taylorSum K (fun k => J k a) u‖ ≤ B*|u|^(K+1))
    {a₀ : L} (h₀ : V a₀ = e) (j : ℕ) (hj : j < K) :
    HasSymbol D (V (δ j a₀))
      (fun x => Complex.I * (iteratedDeriv (j+1) (realPhase C.F x) 0 : ℝ)) := by
  -- a coefficient of the row on a vector with a known symbol
  have hJ {a : L} {f : X → ℂ} (ha : HasSymbol D (V a) f) (k : ℕ) (hk : k ≤ K) :
      HasSymbol D (J k a) (fun x => iteratedDeriv k (fun y : ℝ => C.F x y) 0 * f x) := by
    obtain ⟨B,u₀,hB,hu₀,h⟩ := hjet a
    refine jet_symbol (f := fun u => A.row (r u)) (w := fun k => J k a)
      (fun x => phase_smooth (C.phase x)) C.real ha hB hu₀ (fun u hu => ?_) k hk
    rw [A.action]
    exact h u hu
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have h₁ : HasSymbol D (V a₀) 1 := by rw [h₀]; exact HasSymbol.generator D
  -- the first term of the recursion, from the other ones
  have h₂ : R (r 0) (V (δ j a₀)) = J (j+1) a₀ -
      ∑ i ∈ range j, (j.choose (i+1) : ℂ) • J (i+1) (δ (j-(i+1)) a₀) := by
    rw [hsucc j hj,sum_range_succ',Nat.choose_zero_right,Nat.cast_one,one_smul,Nat.sub_zero,
      hzero,add_sub_cancel_left]
  have h₃ := (hJ h₁ (j+1) hj).sub (HasSymbol.sum (s := range j) fun i hi =>
    (hJ (ih (j-(i+1)) (by have := mem_range.mp hi; omega) (by omega)) (i+1)
      (by have := mem_range.mp hi; omega)).smul (j.choose (i+1) : ℂ))
  rw [← h₂] at h₃
  -- the row at zero rapidity is unitary
  have h₄ := h₃.action (star (A.row (r 0)))
  have h₅ : ρ (star (A.row (r 0))) (R (r 0) (V (δ j a₀))) = V (δ j a₀) := by
    rw [map_star,A.action,← mul_apply_eq_comp,(Unitary.mem_iff.mp (A.unit _)).1,
      one_apply_eq_self]
  rw [h₅] at h₄
  refine h₄.congr ?_
  filter_upwards [C.real 0] with x hx
  have h₆ : (starRingEnd ℂ) (C.F x ((0:ℝ):ℂ)) * C.F x ((0:ℝ):ℂ) = 1 := by
    rw [realPhase_exp (C.phase x) 0,← Complex.exp_conj,← Complex.exp_add]
    simp
  have h₇ := phase_leibniz (C.phase x) j
  rw [sum_range_succ',Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,
    iteratedDeriv_zero] at h₇
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,mul_one,smul_eq_mul,ContinuousMap.star_apply]
  rw [h₇,add_sub_cancel_left,← hx,← mul_assoc]
  change (starRingEnd ℂ) _ * _ * _ = _
  rw [h₆,one_mul]

/-- The symbol of the time derivative of the cyclic vector is the frequency. -/
lemma time_symbol {φ : X → ℝ} (hφ : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ e,
      Complex.exp ((t:ℂ) * φ x * Complex.I) = A.time t x)
    {w : H} (h : HasDerivAt (fun t : ℝ => E.U t e) w 0) :
    HasSymbol D w (fun x => (φ x : ℂ) * Complex.I) := by
  have h₁ := vector_slope h 1
  rw [Complex.ofReal_one,one_smul] at h₁
  refine HasSymbol.limit (a := fun (n : ℕ) x => (n:ℂ) • (A.time (1/n) x - 1)) (fun n => ?_) h₁ ?_
  · rw [E.time_zero,← A.evolution]
    refine ((((HasSymbol.generator D).action _).sub (HasSymbol.generator D)).smul (n:ℂ)).congr
      (.of_forall fun x => ?_)
    simp
  · filter_upwards [ae_all_iff.mpr fun n : ℕ => hφ (1/n)] with x hx
    have h₂ : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ) * φ x * Complex.I))
        (φ x * Complex.I) 0 := by
      have h₃ : HasDerivAt (fun t : ℝ => (t:ℂ) * φ x * Complex.I) (φ x * Complex.I) 0 := by
        have := (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const ((φ x:ℂ) * Complex.I)
        simpa [mul_assoc] using this
      simpa using h₃.cexp
    have h₃ := vector_slope h₂ 1
    simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,Complex.ofReal_one,one_smul] at h₃
    exact h₃.congr fun n => by rw [hx]

/-- **The frequency of a flow** is the combination of the derivatives at zero rapidity of the
phase of the row. It represents the corresponding combination of the conserved charges. -/
theorem Continuation.flow (C : Continuation A D r b) {L : Type*} {V : L → H} {J : ℕ → L → H}
    {δ : ℕ → L → L} {K : ℕ} (hzero : ∀ a, J 0 a = R (r 0) (V a))
    (hsucc : ∀ k < K, ∀ a, J (k+1) a =
      ∑ i ∈ range (k+1), (k.choose i : ℂ) • J i (δ (k-i) a))
    (hjet : ∀ a, ∃ B u₀ : ℝ, 0 ≤ B ∧ 0 < u₀ ∧ ∀ u : ℝ, |u| ≤ u₀ →
      ‖R (r u) (V a) - taylorSum K (fun k => J k a) u‖ ≤ B*|u|^(K+1))
    {a₀ : L} (h₀ : V a₀ = e) {c : Flows} (hc : ∀ j ∈ c.support, j < K) :
    HasSymbol D (∑ j ∈ c.support, (c j : ℂ) • V (δ j a₀))
      (fun x => (frequency C.F c 1 x : ℂ) * Complex.I) := by
  have h₁ := HasSymbol.sum (s := c.support) fun j hj =>
    (C.charge hzero hsucc hjet h₀ j (hc j hj)).smul (c j : ℂ)
  refine h₁.congr (.of_forall fun x => ?_)
  simp only
  rw [frequency,observation,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  unfold realPhase
  ring

end Charges

end Kpz.ThermalPressure.Joint
