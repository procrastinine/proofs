import Kpz.Profile.WaveCyclicAction
import Kpz.Profile.WaveMomentum

/-!
# The momentum of the cyclic charge

The unitary right shift has a continuous multiplier. The principal
argument of that multiplier has the uniform law on the Brillouin zone
because the translates of the normalized single-site charge are
orthonormal.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ρ : C(X,ℂ) →⋆ₐ[ℂ] (Hs d →L[ℂ] Hs d)}
  {f : C(X,ℂ)}


lemma shift_adjoint (m : ℤ) :
    star (ShL (d := d) m) = ShL (-m) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    ShL_apply,ShL_apply,inner_Sh]

lemma shift_unitary (m : ℤ) : ShL (d := d) m ∈ unitary (Hs d →L[ℂ] Hs d) := by
  constructor
  · rw [shift_adjoint]
    exact ContinuousLinearMap.ext (Sh_neg_Sh m)
  rw [shift_adjoint]
  exact ContinuousLinearMap.ext (Sh_Sh_neg m)

lemma shift_power (m : ℕ) (v : Hs d) : (ShL 1 ^ m) v = Sh (m : ℤ) v := by
  induction m with
  | zero => rw [pow_zero,one_apply_eq_self,Nat.cast_zero,Sh_zero]
  | succ m ih =>
    rw [_root_.pow_succ',mul_apply_eq_comp,ih,ShL_apply,Sh_add,Nat.cast_succ,add_comm (1:ℤ)]

lemma normalized_charge (hh : q.IsHermitian) (hq : q ≠ 0) (ht : trace q = 0) :
    ‖ev q‖ = 1 := by
  have h := inner_ev_Sh_ev hh hq ht 0
  rw [Sh_zero,ite_eq_left rfl] at h
  have he := congrArg (RCLike.re (K := ℂ)) h
  rw [← norm_sq_eq_re_inner,RCLike.one_re] at he
  nlinarith [norm_nonneg (ev q)]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma phase_argument (hu : ∀ x, ‖f x‖ = 1) (x : X) :
    Fibre.ph (f x).arg 1 = f x := by
  have h := Complex.norm_mul_exp_arg_mul_I (f x)
  simpa only [hu,Complex.ofReal_one,one_mul,Fibre.ph,Int.cast_one,mul_one] using h

theorem shift_law (hh : q.IsHermitian) (hq : q ≠ 0) (ht : trace q = 0)
    (hu : ∀ x, ‖f x‖ = 1) (hf : ρ f = ShL 1) :
    MeasurePreserving (fun x => (f x).arg) (cyclicLaw ρ (ev q)) brillouin := by
  let k (x : X) := (f x).arg
  have hm : Measurable k := Complex.measurable_arg.comp f.continuous.measurable
  let : IsProbabilityMeasure (cyclicLaw ρ (ev q)) :=
    cyclicLaw_probability _ _ (normalized_charge hh hq ht)
  let : IsProbabilityMeasure ((cyclicLaw ρ (ev q)).map k) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm,brillouin_of_moments ?_ ?_⟩
  · exact (ae_map_iff hm.aemeasurable measurableSet_Ioc).mpr (.of_forall
      fun x => ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩)
  have hp (n : ℕ) : (∫ x, Fibre.ph (k x) n ∂cyclicLaw ρ (ev q)) =
      if (n : ℤ) = 0 then 1 else 0 := by
    have he (x : X) : Fibre.ph (k x) n = (f^n) x := by
      rw [ContinuousMap.pow_apply,← phase_argument hu x]
      simp only [k,Fibre.ph,Int.cast_one,mul_one,Int.cast_natCast]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [he]
    rw [integral_cyclicLaw,map_pow,hf,shift_power,inner_ev_Sh_ev hh hq ht]
  intro j
  rw [integral_map hm.aemeasurable (Fibre.continuous_ph j).aestronglyMeasurable]
  obtain ⟨m,rfl|rfl⟩ := Int.eq_nat_or_neg j
  · exact hp m
  simp_rw [← Fibre.conj_ph]
  rw [integral_conj,hp]
  split_ifs <;> simp_all only [neg_eq_zero,map_one,map_zero,not_true_eq_false]

end Kpz.Profile.Cut
