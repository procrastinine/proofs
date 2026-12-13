module

public import Squeezing.VelocityPointerLimit

@[expose] public section

/-!
# Cross term between the increment and the clipped charge

The lower bound on the clipped equilibrium response has a matching
upper bound from the same detailed-balance identity. This gives a
two-sided limit for the real part of the chord times the clipped charge,
without any concentration assumption on the transition frequencies.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {d : Scale} {r ε k u : ℝ} {g : ∀ n, Gibbs r (d.step n)}


theorem row_upper (hk : 0 ≤ k) (he : 0 < ε) (x a b : ℝ) :
    a*clip k x - b*clip k (x-ε) ≤ ε + ε*|a-1| + k*|a-b| := by
  have hd := clip_lip k (show x-ε ≤ x by linarith)
  have ha : (a-1)*(clip k x-clip k (x-ε)) ≤ ε*|a-1| := by
    apply le_trans (le_abs_self _) _
    rw [abs_mul,abs_of_nonneg hd.1,mul_comm ε]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd.2]) (abs_nonneg _)
  have hb : (a-b)*clip k (x-ε) ≤ k*|a-b| := by
    apply le_trans (le_abs_self _) _
    rw [abs_mul,mul_comm k]
    exact mul_le_mul_of_nonneg_left (abs_clip hk _) (abs_nonneg _)
  linarith only [ha,hb,hd.2]

theorem difference_upper (s : Gibbs r ε) (hk : 0 ≤ k) :
    s.difference (clip k) ≤ ε + ε*s.defect + k*s.asymmetry := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left
    (row_upper hk s.spacing (s.q i) (s.row i) (s.col i)) (s.prob i)
  simp only [mul_add,Finset.sum_add_distrib] at hh
  unfold Gibbs.difference Gibbs.defect Gibbs.asymmetry
  rw [←Finset.sum_mul,s.sum,one_mul] at hh
  simp only [Finset.mul_sum]
  simpa only [mul_left_comm] using hh

theorem cross_upper (s : Gibbs r ε) (hk : 0 ≤ k) :
    s.law.cross k ≤ 1 + s.defect + k*(s.asymmetry/ε) + k*r^2*ε*s.gaps := by
  have hh := (abs_le.mp (s.ward hk (abs_clip hk))).2
  change s.test (clip k) ≤ _
  have he := s.spacing
  apply (mul_le_mul_iff_right₀ he).mp
  rw [show ε*(1+s.defect+k*(s.asymmetry/ε)+k*r^2*ε*s.gaps) =
        ε + ε*s.defect + k*s.asymmetry + k*(r*ε)^2*s.gaps by field_simp]
  linarith only [hh,difference_upper s hk]

theorem cross_limit (h : Ordered d g) :
    Tendsto (fun z => (g z.2).law.cross z.1) successive (𝓝 1) := by
  obtain ⟨C,_,hc⟩ := h.control.response
  obtain ⟨B,_,hb⟩ := h.energy
  have he : Tendsto (fun z => 1-C/z.1) successive (𝓝 1) := by
    simpa only [sub_zero] using (cut.const_div_atTop C).const_sub 1
  have hf : Tendsto (fun z => 1+(g z.2).defect + z.1*((g z.2).asymmetry/d.step z.2) +
      z.1*r^2*d.step z.2*B) successive (𝓝 1) := by
    apply Pointer.fixed (F:=fun k n =>
      1+(g n).defect+k*((g n).asymmetry/d.step n)+k*r^2*d.step n*B)
    exact Eventually.of_forall fun k => by
      simpa using ((h.radius.const_add 1).add (h.comm.const_mul k)).add
        ((d.small.const_mul (k*r^2)).mul_const B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he hf
    (eventually_curry_iff.mpr ((eventually_ge_atTop (1:ℝ)).mono hc)) ?_
  filter_upwards [cut.eventually (eventually_ge_atTop (0:ℝ)),size.eventually hb] with z hz hv
  exact (cross_upper (g z.2) hz).trans (add_le_add_right (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (mul_nonneg hz (sq_nonneg _)) (d.pos _).le)) _)

def chordCross (s : Law) (k u : ℝ) :=
  s.avg fun i => (chord u (s.gap i)).re * clip k (s.charge i)

theorem chord_cross_bound (s : Law) (hk : 0 ≤ k) (hu : 0 < u) :
    |chordCross s k u - s.cross k| ≤ 2*k*u*s.total := by
  rw [chordCross,Law.cross,Law.total,←s.avg_mul,Law.avg,Law.avg,Law.avg,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_of_nonneg (s.positive _),abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (chord_dist hu _) (abs_clip hk _)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)) (s.positive _)

theorem chord_cross_limit {v : ℕ → ℝ} (h : Ordered d g) (hu : Window d v) :
    Tendsto (fun z => chordCross (g z.2).law z.1 (v z.2)) successive (𝓝 1) := by
  obtain ⟨B,_,hb⟩ := h.control.total
  have hh : Tendsto (fun z => 2*z.1*v z.2*B) successive (𝓝 0) := by
    apply Pointer.fixed (F:=fun k n => 2*k*v n*B)
    exact Eventually.of_forall fun k => by simpa using (hu.small.const_mul (2*k)).mul_const B
  refine (cross_limit h).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ hh)
  filter_upwards [cut.eventually (eventually_ge_atTop (0:ℝ)),size.eventually hb] with z hz hv
  rw [dist_comm,Real.dist_eq]
  exact (chord_cross_bound _ hz (hu.pos _)).trans (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (mul_nonneg (by norm_num) hz) (hu.pos _).le))


end Squeezing.Velocity.Pointer.Seed
