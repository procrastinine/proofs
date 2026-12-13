module

public import Squeezing.ProductCostProtocol
public import Squeezing.GibbsContinuity

@[expose] public section

/-!
# Attainment of the joint minimum over time and transverse axes

Continuity of the density suffices. The objective is continuous on
a compact set whenever the mean spin stays nonzero on the interval.
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Conjecture Mixed MixedNoise
open GraphCost (times best)
open Filter
open scoped Topology

theorem circle : IsCompact {x : ℝ × ℝ | x.1^2+x.2^2=1} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc.prod isCompact_Icc : IsCompact
      ((Set.Icc (-1:ℝ) 1) ×ˢ (Set.Icc (-1:ℝ) 1)))
  · exact isClosed_eq (by fun_prop) continuous_const
  rintro ⟨u,v⟩ (h : u^2+v^2=1)
  change (-1 ≤ u ∧ u ≤ 1) ∧ (-1 ≤ v ∧ v ≤ 1)
  constructor <;> constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]

theorem attained {n : ℕ} {ρ : ℝ → Op (n+2)} {C : ℝ} (hC : 0 < C)
    (hr : Continuous ρ) (hd : ∀ t ∈ times n C, Centered (ρ t))
    (hp : ∀ t ∈ times n C, magnetization (ρ t) ≠ 0) :
    ∃ t ∈ times n C, cost (ρ t) = best ρ C ∧ Witness (ρ t) (best ρ C) := by
  let S := (times n C) ×ˢ {x : ℝ × ℝ | x.1^2+x.2^2=1}
  let f := fun x : ℝ × ℝ × ℝ => (secondY (ρ x.1)*x.2.1^2 +
    2*cross (ρ x.1)*x.2.1*x.2.2+x.2.2^2)/magnetization (ρ x.1)^2
  have hc : IsCompact S := isCompact_Icc.prod circle
  have he : S.Nonempty := ⟨(0,1,0),⟨le_rfl,by positivity⟩,by norm_num⟩
  have hm (A : Op (n+2)) : Continuous (fun x : ℝ × ℝ × ℝ => mean (ρ x.1) A) :=
    Complex.continuous_re.comp ((GibbsContinuity.trace_continuous _).comp
      ((hr.comp continuous_fst).mul continuous_const))
  have hf : ContinuousOn f S := by
    apply ContinuousOn.div
    · unfold secondY cross
      fun_prop
    · exact ((continuous_const.mul (hm (jx _))).pow 2).continuousOn
    exact fun x hx => pow_ne_zero 2 (hp _ hx.1)
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn he hf
  have hw : Witness (ρ x.1) (f x) := by
    rw [(hd _ hx.1).plane]
    refine ⟨hp _ hx.1,x.2.1,x.2.2,hx.2,le_of_eq ?_⟩
    unfold f
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (hp _ hx.1))]
  have hl (t) (ht : t ∈ times n C) : f x ≤ cost (ρ t) := by
    apply le_csInf ⟨_,(hd _ ht).trial (hp _ ht)⟩
    intro q hq
    obtain ⟨h,u,v,hu,hv⟩ := (hd _ ht).plane.mp hq
    exact (hmin (show (t,u,v) ∈ S from ⟨ht,hu⟩)).trans
      ((div_le_iff₀ (sq_pos_of_ne_zero h)).mpr hv)
  have hb : f x ≤ best ρ C := by
    apply le_csInf (Set.image_nonempty.mpr ⟨x.1,hx.1⟩)
    rintro _ ⟨t,ht,rfl⟩
    exact hl t ht
  have hu : best ρ C ≤ cost (ρ x.1) := by
    apply csInf_le _ (Set.mem_image_of_mem _ hx.1)
    refine ⟨f x,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hl t ht
  have hh : cost (ρ x.1) ≤ f x :=
    csInf_le ⟨0,fun _ h => (hd _ hx.1).witness_nonnegative h⟩ hw
  exact ⟨x.1,hx.1,(hh.trans hb).antisymm hu,hw.mono hb⟩

theorem Family.attained {n : ℕ → ℕ} {H : ∀ k, Op (n k+2)}
    {p a C : ℝ} {R : ℕ → ℝ}
    (h : Family (n:=n) (fun k => DiffuseSpin.output (H k) p) p a R) (hC : 0 < C) :
    ∀ᶠ k in atTop, ∃ t ∈ times (n k) C,
      cost (DiffuseSpin.output (H k) p t) = best (DiffuseSpin.output (H k) p) C ∧
      Witness (DiffuseSpin.output (H k) p t) (best (DiffuseSpin.output (H k) p) C) := by
  filter_upwards [h.finite,h.signal C] with k hk hu
  exact ProductCost.attained hC (ProductEnergy.evolution_continuous _ _)
    (fun t ht => (hk t ht.1).centered) hu

end Squeezing.ProductCost
