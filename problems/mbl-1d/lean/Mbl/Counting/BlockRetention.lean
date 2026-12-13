module

public import Mbl.Counting.BlockSelect

/-!
# Retention of a function of the block charge

The two-time experiment includes the disorder and the time sampled in
the triangular window. The hypotheses on its law are exactly the two
product marginals and the balance of transfers in `Measurements`.
For a limit of experiments we assume convergence of the single-cut
probabilities and of the connected two-time block correlations. In
the quantum application the latter limits must be identified with the
windowed memories. No joint limit for the transfers is assumed.

A finite grid of angles gives the same spacing and memory threshold
as triangular averaging over a continuous interval of angles.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting

open Finset MeasureTheory
open scoped BigOperators

namespace Block

variable {S : Type*} [Fintype S] {s : Site S} {ε R : ℝ} {m d q : ℕ}

section Finite

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A single experiment, with no assumption of spatial stationarity.
A lower bound on the average of the cut probabilities suffices. -/
theorem Measurements.retention (hε : 0 < ε) (he : ε < 1/2) (hR : 0 ≤ R)
    (b : Measurements s P (cuts ε) (spacing s ε R))
    (hp : cuts ε * ε ≤ ∑ i, P.real (b.event R i)) :
    ∃ i j : Fin (cuts ε), i ≠ j ∧ ∃ θ : ℝ, |θ| ≤ width s R ∧
      ε^2/16 ≤ max (b.memory i j (fun x => Real.cos (θ*x)))
        (b.memory i j (fun x => Real.sin (θ*x))) := by
  have hl := b.lower (width_pos s hR).le (width_le s hR) (width_close s hR)
    (points_pos hε) (resolved s hε he hR le_rfl) (cuts ε * ε)
  exact choose_pair hε (cuts_pos hε) (points_pos hε) (width_pos s hR).le
    (positive_sum (cuts_lower hε) hp (points_lower hε) hl)

end Finite

open Filter
open scoped Topology

variable {V : Type*} {l : Filter V} {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]
    {P : ∀ v, Measure (Ω v)} [∀ v, IsProbabilityMeasure (P v)]

/-- The finite angular grid only uses finitely many pointwise limits. -/
theorem sumMemory_tendsto {F : V → Fin m → Fin m → (ℝ → ℝ) → ℝ}
    {M : Fin m → Fin m → (ℝ → ℝ) → ℝ}
    {a : ℝ} (ha : 0 ≤ a)
    (hM : ∀ i j, i ≠ j → ∀ θ : ℝ, |θ| ≤ a →
      Tendsto (fun v => trig (F v i j) θ) l (𝓝 (trig (M i j) θ))) (q : ℕ) :
    Tendsto (fun v => sumMemory a q (F v)) l (𝓝 (sumMemory a q M)) := by
  unfold sumMemory
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  by_cases h : i = j
  · simp only [h,↓reduceIte]
    exact tendsto_const_nhds
  simp only [h,↓reduceIte]
  refine tendsto_finsetSum _ fun u hu => tendsto_finsetSum _ fun v hv => ?_
  exact hM i j h _ (angle_bound ha hu hv)

/-- Pass the pair estimate to the line using only the stated marginal
limits. Each finite volume may have its own probability space. -/
theorem lower_limit [l.NeBot] (b : ∀ v, Measurements s (P v) m d)
    {M : Fin m → Fin m → (ℝ → ℝ) → ℝ} {p : Fin m → ℝ}
    (hp : ∀ i, Tendsto (fun v => (P v).real ((b v).event R i)) l (𝓝 (p i)))
    (hM : ∀ i j, i ≠ j → ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun v => (b v).memory i j f) l (𝓝 (M i j f)))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ s.radius) (hR : a*(2*R) ≤ 1/2)
    (hq : 0 < q) (hd : 4*(q : ℝ)^2 ≤ d*a^2) (z : ℝ) :
    (3/4 : ℝ)*q^2 * ((2*z-1)*(∑ i, p i) - z^2) -
      (m : ℝ)^2 * (2*q) ≤ sumMemory a q M := by
  have ht := tendsto_finsetSum univ (fun i _ => hp i)
  refine le_of_tendsto_of_tendsto
    ((((ht.const_mul (2*z-1)).sub tendsto_const_nhds).const_mul _).sub tendsto_const_nhds)
    (sumMemory_tendsto (F := fun v => (b v).memory) ha ?_ q) ?_
  · intro i j h θ _
    exact (hM i j h _ (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (hM i j h _ (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  exact Eventually.of_forall fun v => (b v).lower ha ha' hR hq hd z

/-- When at least ε of the transfer distribution stays within R, one
of sine and cosine of the total charge on some block retains connected
memory at least ε²/16. The block length is bounded by a charge-dependent
constant times ε⁻⁵(1+R)². Stationarity is needed only for the limits
appearing in hp and hM. -/
theorem retention [l.NeBot] (hε : 0 < ε) (he : ε < 1/2) (hR : 0 ≤ R)
    (b : ∀ v, Measurements s (P v) (cuts ε) (spacing s ε R))
    {p : ℝ} (hp : ∀ i, Tendsto (fun v => (P v).real ((b v).event R i)) l (𝓝 p))
    {M : ℕ → (ℝ → ℝ) → ℝ}
    (hM : ∀ i j, i ≠ j → ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun v => (b v).memory i j f) l (𝓝 (M (distance (spacing s ε R) i j) f)))
    (hprob : ε ≤ p) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ lengthConstant s / ε^5 * (1+R)^2 ∧
      ∃ θ ∈ Set.Icc (-1 : ℝ) 1, ε^2/16 ≤
        max (M n (fun x => Real.cos (θ*x))) (M n (fun x => Real.sin (θ*x))) := by
  have hl := lower_limit b (p := fun _ => p) hp
    (M := fun i j => M (distance (spacing s ε R) i j)) hM
    (width_pos s hR).le (width_le s hR) (width_close s hR) (points_pos hε)
    (resolved s hε he hR le_rfl) (cuts ε * ε)
  have hb : cuts ε * ε ≤ ∑ _i : Fin (cuts ε), p := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg _)
  obtain ⟨i,j,hij,θ,hθ,hmem⟩ := choose_pair hε (cuts_pos hε) (points_pos hε)
    (width_pos s hR).le (positive_sum (cuts_lower hε) hb (points_lower hε) hl)
  obtain ⟨hn,hn'⟩ := distance_bounds (spacing s ε R) i j hij
  refine ⟨_,(spacing_pos s hε hR).trans_le hn,length_bound s hε he hR hn',θ,?_,hmem⟩
  exact abs_le.mp (hθ.trans ((width_le s hR).trans (s.radius_le.trans (by norm_num))))

/-- If the connected sine and cosine memories vanish at every fixed
block length and frequency, then the transfer probability in any fixed
range tends to zero. Only finitely many angles are needed for each
accuracy, so no uniformity in angle or length is required. -/
theorem escape [l.NeBot] {T : Type*} {u : Filter T} {A : T → V → Type*}
    [∀ t v, MeasurableSpace (A t v)] {Q : ∀ t v, Measure (A t v)}
    [∀ t v, IsProbabilityMeasure (Q t v)] (hR : 0 ≤ R)
    {p : T → ℝ} {M : T → ℕ → (ℝ → ℝ) → ℝ}
    (hvol : ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∀ t, ∃ b : ∀ v,
        Measurements s (Q t v) (cuts ε) (spacing s ε R),
      (∀ i, Tendsto (fun v => (Q t v).real ((b v).event R i)) l (𝓝 (p t))) ∧
      ∀ i j, i ≠ j → ∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun v => (b v).memory i j f) l
          (𝓝 (M t (distance (spacing s ε R) i j) f)))
    (hloss : ∀ n : ℕ, 0 < n → ∀ θ : ℝ, |θ| ≤ 1 →
      Tendsto (fun t => trig (M t n) θ) u (𝓝 0)) :
    Tendsto p u (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    refine Eventually.of_forall fun t => hr.trans_le ?_
    obtain ⟨b,hb,_⟩ := hvol (1/4) (by norm_num) (by norm_num) t
    exact ge_of_tendsto (hb ⟨0,cuts_pos (by norm_num : (0 : ℝ) < 1/4)⟩)
      (Eventually.of_forall fun _ => measureReal_nonneg)
  intro r hr
  let ε := min r (1/4)
  have hε : 0 < ε := lt_min hr (by norm_num)
  have he : ε < 1/2 := min_lt_of_right_lt (by norm_num)
  let F (t : T) (i j : Fin (cuts ε)) := M t (distance (spacing s ε R) i j)
  have ht : Tendsto (fun t => sumMemory (width s R) (points ε) (F t)) u (𝓝 0) := by
    let Z (_ _ : Fin (cuts ε)) (_ : ℝ → ℝ) := (0 : ℝ)
    have hz : sumMemory (width s R) (points ε) Z = 0 := by simp [sumMemory,trig,Z]
    rw [← hz]
    refine sumMemory_tendsto (width_pos s hR).le ?_ _
    intro i j hij θ hθ
    have hn := (spacing_pos s hε hR).trans_le (distance_bounds (spacing s ε R) i j hij).1
    have hθ' := hθ.trans ((width_le s hR).trans (s.radius_le.trans (by norm_num : (1:ℝ)/4 ≤ 1)))
    simpa only [Z,trig,add_zero,F] using hloss _ hn _ hθ'
  have hc := cuts_pos hε
  have hq := points_pos hε
  have hpos : 0 < (cuts ε : ℝ)^2 * ((points ε : ℝ)^2 * (ε^2/8)) := by positivity
  filter_upwards [ht.eventually_lt_const hpos] with t hsmall
  by_contra! h
  obtain ⟨b,hp,hM⟩ := hvol ε hε he t
  have hl := lower_limit b (p := fun _ => p t) hp (M := F t) hM
    (width_pos s hR).le (width_le s hR) (width_close s hR) hq
    (resolved s hε he hR le_rfl) (cuts ε * ε)
  have hb : cuts ε * ε ≤ ∑ _i : Fin (cuts ε), p t := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((min_le_left r (1/4)).trans h) (Nat.cast_nonneg _)
  exact hsmall.not_ge (positive_sum (cuts_lower hε) hb (points_lower hε) hl)

end Block

end Mbl.Counting
