module

public import Quench.Protocol.Dyson

/-!
# Testing a hierarchy against a limit of pulse combinations

A finite linear combination of known readings is known. With a
uniformly bounded kernel, this remains true after passing to a
pointwise limit on ordered configurations. Uniformity in the
physical systems follows from the common integrable majorant.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {α ι β : Type*} {l : Filter ι} {W : ι → Marks α} {U : Majorant}
    {K : Marks α} {G : β → Marks α} {R : ℝ}

def combine [Fintype β] (w : β → ℂ) (G : β → Marks α) : Marks α :=
  fun n a x => ∑ b, w b * G b n a x

theorem combine_meas [Fintype β] (h : ∀ b, Controlled (G b) R)
    (w : β → ℂ) (n : ℕ) (a : Fin n → α) : Measurable (combine w G n a) :=
  Finset.measurable_sum _ (fun b _ => measurable_const.mul ((h b).meas n a))

variable [Fintype α]

def Compared (l : Filter ι) (W : ι → Marks α) (K : Marks α) :=
  Tendsto (fun i => pairing (W i) K) l (𝓝 0)

theorem Dominated.combine_order [Fintype β] (h : Dominated W U)
    (hG : ∀ b, Controlled (G b) R) (w : β → ℂ) (i : ι) (n : ℕ) :
    orderTerm (W i) (combine w G) n = ∑ b, w b * orderTerm (W i) (G b) n := by
  simp only [orderTerm,combine,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b (a : Fin n → α) => w b * ∫ x, W i n a x * G b n a x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (W i n a _) (w _)]
  rw [integral_finsetSum _ (fun b _ => (h.mul_int (hG b) i n a).const_mul (w b))]
  simp only [integral_const_mul]

theorem Dominated.combine_pairing [Fintype β] (h : Dominated W U)
    (hG : ∀ b, Controlled (G b) R) (w : β → ℂ) (i : ι) :
    pairing (W i) (combine w G) = ∑ b, w b * pairing (W i) (G b) := by
  simp only [pairing,h.combine_order hG]
  rw [Summable.tsum_finsetSum (f := fun b n => w b * orderTerm (W i) (G b) n)
    (fun b _ => (h.summable (hG b) i).mul_left _)]
  simp only [tsum_mul_left]

theorem compared_combine [Fintype β] (h : Dominated W U)
    (hG : ∀ b, Controlled (G b) R) (hc : ∀ b, Compared l W (G b)) (w : β → ℂ) :
    Compared l W (combine w G) := by
  simp only [Compared,h.combine_pairing hG]
  simpa using tendsto_finsetSum Finset.univ (fun b _ => (show
    Tendsto (fun i => pairing (W i) (G b)) l (𝓝 0) from hc b).const_mul (w b))

variable {d : Filter β} [d.IsCountablyGenerated]

omit [Fintype α] in
theorem Dominated.test_integral (h : Dominated W U) (hk : Controlled K R)
    (hG : ∀ b, Controlled (G b) R)
    (ht : ∀ n a x, Ordered x → Tendsto (fun b => G b n a x) d (𝓝 (K n a x)))
    (n : ℕ) (a : Fin n → α) :
    Tendsto (fun p : ι × β => (∫ x, W p.1 n a x * G p.2 n a x) -
        ∫ x, W p.1 n a x * K n a x) (⊤ ×ˢ d) (𝓝 0) := by
  simp only [← integral_sub (h.mul_int (hG _) _ _ _) (h.mul_int hk _ _ _)]
  rw [← integral_zero (α := Angles n) (G := ℂ) (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => U n x * R ^ n + U n x * R ^ n) (.of_forall fun p =>
      ((h.mul_int (hG p.2) p.1 n a).sub (h.mul_int hk p.1 n a)).aestronglyMeasurable)
    (.of_forall fun p => .of_forall fun x =>
      (norm_sub_le _ _).trans (add_le_add (h.mul_bound (hG p.2) p.1 n a x)
        (h.mul_bound hk p.1 n a x))) (((h.integrable n).mul_const _).add
          ((h.integrable n).mul_const _)) (.of_forall fun x => ?_)
  by_cases ho : Ordered x
  · simp only [← mul_sub]
    apply squeeze_zero_norm (a := fun p => U n x * ‖G p.2 n a x - K n a x‖)
    · intro p
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h.bound _ _ _ _) (norm_nonneg _)
    simpa using ((((ht n a x ho).comp (tendsto_snd (f := (⊤ : Filter ι)))).sub_const
      (K n a x)).norm.const_mul (U n x))
  simp only [h.support _ _ _ _ ho,zero_mul,sub_zero]
  exact tendsto_const_nhds

theorem Dominated.test_pairing (h : Dominated W U) (hk : Controlled K R)
    (hG : ∀ b, Controlled (G b) R)
    (ht : ∀ n a x, Ordered x → Tendsto (fun b => G b n a x) d (𝓝 (K n a x))) :
    Tendsto (fun p : ι × β => pairing (W p.1) (G p.2) - pairing (W p.1) K)
      (⊤ ×ˢ d) (𝓝 0) := by
  have hs : ∀ n, Tendsto (fun p : ι × β =>
      orderTerm (W p.1) (G p.2) n - orderTerm (W p.1) K n) (⊤ ×ˢ d) (𝓝 0) := by
    intro n
    simpa [orderTerm,Finset.sum_sub_distrib] using
      tendsto_finsetSum Finset.univ (fun a _ => h.test_integral hk hG ht n a)
  have hu := h.tail _ (mul_nonneg (Nat.cast_nonneg (Fintype.card α)) hk.nonneg)
  simp only [pairing,← Summable.tsum_sub (h.summable (hG _) _) (h.summable hk _)]
  simpa using tendsto_tsum_of_dominated_convergence
    (f := fun (p : ι × β) n => orderTerm (W p.1) (G p.2) n - orderTerm (W p.1) K n)
    (g := fun _ => 0) (hu.add hu) hs (.of_forall fun p n => (norm_sub_le _ _).trans
      (add_le_add (h.order_bound (hG _) _ _) (h.order_bound hk _ _)))

theorem compared_limit [d.NeBot] (h : Dominated W U) (hk : Controlled K R)
    (hG : ∀ b, Controlled (G b) R) (hc : ∀ b, Compared l W (G b))
    (ht : ∀ n a x, Ordered x → Tendsto (fun b => G b n a x) d (𝓝 (K n a x))) :
    Compared l W K := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,hA,B,hB,hf⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp
    (h.test_pairing hk hG ht) _ (half_pos hε))
  obtain ⟨b,hb⟩ := hB.exists
  filter_upwards [Metric.tendsto_nhds.mp (hc b) _ (half_pos hε)] with i hi
  have he := hf (eventually_top.mp hA i) hb
  rw [dist_zero_right,← dist_eq_norm,dist_comm] at he
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add he hi).trans_eq (add_halves _))

end Quench.Protocol
end
