import Kpz.ThermalTransport.Flow

/-!
# Convergence from a local hierarchy of derivatives

The thermal spaces for different volumes need not coincide. Instead of
comparing their vectors we compare scalar pairings. At every fixed order
of differentiation the local commutator describes the derivative once
the volume is large enough. A bound at that order suffices, since the
volume limit can be taken before sending the Taylor order to infinity.
-/

noncomputable section

open Kpz.Setting Filter Set
open scoped Topology

namespace Kpz.ThermalTransport

section Taylor

variable {ι V : Type*} {l : Filter ι} {K : V → V} {M : V → ℝ}
    {f : ι → V → ℝ → ℂ}

private lemma majorant_deriv (ε z C : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => ε + ε*z*u +
      (z^(n+1)/((n+1).factorial:ℝ) * C) * u^(n+1))
      (z * (ε + (z^n/(n.factorial:ℝ) * C) * x^n)) x := by
  have h := ((hasDerivAt_const x ε).add ((hasDerivAt_id' x).const_mul (ε*z))).add
    (((hasDerivAt_id' x).pow (n+1)).const_mul (z^(n+1)/((n+1).factorial:ℝ)*C))
  refine h.congr_deriv ?_
  simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h₁ : (n:ℝ)+1 ≠ 0 := by positivity
  have h₂ : (n.factorial:ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  ring

/-- A bound on a finite interval from a single higher derivative and
smallness of the lower derivatives at one endpoint. The interval is
parametrized by $x$ in $[0,1]$ so both signs of time are included. -/
private theorem remainder_bound
    (hd : ∀ v, ∀ᶠ i in l, ∀ t, HasDerivAt (f i v) (Complex.I * f i (K v) t) t)
    (hb : ∀ v, ∀ᶠ i in l, ∀ t, ‖f i v t‖ ≤ M v)
    {s : ℝ} (h₀ : ∀ v, Tendsto (fun i => f i v s) l (𝓝 0))
    (t : ℝ) (n : ℕ) (v : V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ Icc (0:ℝ) 1, ‖f i v (s+t*x)‖ ≤
      ε + (|t|^n/(n.factorial:ℝ) * M (K^[n] v)) * x^n := by
  induction n generalizing v ε with
  | zero =>
    filter_upwards [hb v] with i hi x _
    simpa using (hi (s+t*x)).trans (le_add_of_nonneg_left he.le)
  | succ n ih =>
    let δ := ε/(1+|t|)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [hd v,ih (K v) hδ,(Metric.tendsto_nhds.mp (h₀ v)) δ hδ] with i hi h' hinit
    rw [dist_zero_right] at hinit
    let g (x : ℝ) := f i v (s+t*x)
    let g' (x : ℝ) := t • (Complex.I * f i (K v) (s+t*x))
    have hg (x : ℝ) : HasDerivAt g (g' x) x := by
      simpa only [g,g',Function.comp_def,Pi.add_apply,mul_one,zero_add] using
        (hi (s+t*x)).scomp x ((hasDerivAt_const x s).add ((hasDerivAt_id' x).const_mul t))
    have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (a := 0) (b := 1) hc.continuousOn (fun x _ => (hg x).hasDerivWithinAt)
      (by simpa [g] using hinit.le) (majorant_deriv δ |t| (M (K^[n] (K v))) n)
      (fun x hx => by
        rw [show g' x = _ from rfl,norm_smul,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul]
        exact mul_le_mul_of_nonneg_left (h' x (Ico_subset_Icc_self hx)) (abs_nonneg _))
    intro x hx
    rw [Function.iterate_succ_apply]
    refine (h hx).trans (add_le_add_left ?_ _)
    calc
      δ + δ * |t| * x ≤ δ + δ * |t| * 1 := by gcongr; exact hx.2
      _ = ε := by
        unfold δ
        have : 0 < 1 + |t| := by positivity
        field_simp

/-- Propagate convergence at the initial time to every time. The
hypotheses on the derivative and its bound are eventual for each fixed
local observable, with no common threshold required over all orders. -/
theorem limit_of_derivatives
    (hd : ∀ v, ∀ᶠ i in l, ∀ t, HasDerivAt (f i v) (Complex.I * f i (K v) t) t)
    (hb : ∀ v, ∀ᶠ i in l, ∀ t, ‖f i v t‖ ≤ M v)
    (h₀ : ∀ v, Tendsto (fun i => f i v 0) l (𝓝 0))
    {R : ℝ} (hR : 0 < R)
    (hs : ∀ v t, |t| < R → Summable fun n : ℕ => |t|^n/(n.factorial:ℝ) * M (K^[n] v))
    (t : ℝ) (v : V) : Tendsto (fun i => f i v t) l (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|t|/R)
  have hpos : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let u := t/n
  have hu : |u| < R := by
    unfold u
    rw [abs_div,abs_of_pos hpos,div_lt_iff₀ hpos,mul_comm]
    exact (div_lt_iff₀ hR).mp hn
  have h (m : ℕ) (w : V) : Tendsto (fun i => f i w (m*u)) l (𝓝 0) := by
    induction m generalizing w with
    | zero => simpa using h₀ w
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Metric.tendsto_nhds]
      intro ε he
      obtain ⟨N,hN⟩ := ((hs w u hu).tendsto_atTop_zero.eventually
        (gt_mem_nhds (half_pos he))).exists
      filter_upwards [remainder_bound hd hb ih u N w (half_pos he)] with i hi
      rw [dist_zero_right]
      have ht := hi 1 (right_mem_Icc.mpr zero_le_one)
      rw [one_pow,mul_one,mul_one] at ht
      exact ht.trans_lt ((add_lt_add_right hN _).trans_eq (add_halves ε))
  simpa only [u,mul_div_cancel₀ _ hpos.ne'] using h n v

end Taylor

namespace InvariantForm

variable {d : ℕ} [NeZero d] {η : Bond d} (F : InvariantForm η)

/-- Apply the derivative criterion with a bound in the norm of the
limiting thermal space. -/
theorem scalar_limit {ι : Type*} {l : Filter ι} {f : ι → Loc d → ℝ → ℂ}
    (hd : ∀ v, ∀ᶠ i in l, ∀ t, HasDerivAt (f i v) (Complex.I * f i (η.Kloc v) t) t)
    {D : ℝ} (hb : ∀ v, ∀ᶠ i in l, ∀ t, ‖f i v t‖ ≤ D * (‖F.embed v‖+1))
    (h₀ : ∀ v, Tendsto (fun i => f i v 0) l (𝓝 0))
    (t : ℝ) (v : Loc d) : Tendsto (fun i => f i v t) l (𝓝 0) := by
  refine limit_of_derivatives (K := η.Kloc) (M := fun w => D * (‖F.embed w‖+1))
    hd hb h₀ F.analytic.pos ?_ t v
  intro w u hu
  have h := F.analytic.summ (F.embed.rangeRestrict w) u hu
  simp_rw [F.K_pow] at h
  have he (n : ℕ) : η.Kloc^[n] w = (η.Kloc^n) w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ_apply]
  refine ((h.add (Real.summable_pow_div_factorial |u|)).mul_left D).congr fun n => ?_
  change D * (|u|^n/(n.factorial:ℝ) * ‖F.embed ((η.Kloc^n) w)‖ + |u|^n/n.factorial) =
    |u|^n/(n.factorial:ℝ) * (D * (‖F.embed (η.Kloc^[n] w)‖+1))
  rw [he]; ring

end InvariantForm
end Kpz.ThermalTransport
