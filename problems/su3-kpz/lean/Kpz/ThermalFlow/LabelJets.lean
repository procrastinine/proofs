import Kpz.YangianEnergy.Scalar

/-!
# Derivatives of the labels of an auxiliary graph

The edge equation at zero rapidity gives a sum of derivatives at
its vertices in terms of a difference one order lower. Following
a shortest path to the root bounds all jets by graph size and the
smallest gap. The dimensions of the eigenspaces are irrelevant.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian.PairSpectrum.Labels

variable {N : ℕ} {G : LieAlg N}
  {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] [Nonempty α]
  {A : Rep G α} {V : Rep G ι} {J : Type*} [Fintype J] {S : PairSpectrum A V J}
  {root : J} {z : ℝ → J → ℂ} (h : S.Labels root z)

include h

theorem contDiff (j : J) (n : ℕ) : ContDiff ℝ n (fun u => z u j) := by
  apply along_graph (p := fun k => ContDiff ℝ n (fun u => z u k))
    S.preconnected (root := root) _ _ j
  · simp only [h.root_value]
    exact contDiff_const
  · intro i k e hk
    rw [show (fun u => z u i) = (fun u => phase (S.x i - S.x k) u * z u k)
      from funext (h.step e)]
    exact (phase_smooth (sub_ne_zero.mpr (h.gaps e)) n).mul hk

theorem smooth_operator : ContDiff ℝ ∞ (fun u => S.op (z u)) := by
  refine contDiff_infty.mpr fun n => ?_
  exact ContDiff.sum (f := fun j u => z u j • S.P j) fun j _ =>
    (h.contDiff j n).smul_const _

theorem op_iterated (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun t => S.op (z t)) u =
      S.op (fun j => iteratedDeriv n (fun t => z t j) u) := by
  have hs (j) (_ : j ∈ univ) : ContDiffAt ℝ (n : WithTop ℕ∞)
      (fun t => z t j • S.P j) u := ((h.contDiff j n).smul_const _).contDiffAt
  unfold PairSpectrum.op
  rw [iteratedDeriv_fun_sum (f := fun j t => z t j • S.P j) hs]
  exact sum_congr rfl fun j _ => iteratedDeriv_smul_const (h.contDiff j n).contDiffAt _

theorem step_iterated {i j : J} (e : S.graph.Adj i j) (n : ℕ) :
    (Complex.I/2 * ((S.x i - S.x j : ℝ):ℂ)) *
      (iteratedDeriv (n+1) (fun u => z u i) 0 + iteratedDeriv (n+1) (fun u => z u j) 0) =
    ((n+1:ℕ):ℂ) * (iteratedDeriv n (fun u => z u i) 0 - iteratedDeriv n (fun u => z u j) 0) := by
  have he : (fun u => (Complex.I/2*((S.x i - S.x j : ℝ):ℂ)) * (z u i + z u j)) =
      (fun u : ℝ => (u:ℂ) * (z u i - z u j)) := by
    funext u
    rw [Complex.ofReal_sub]
    linear_combination -(h.ratios u e)
  rw [← iteratedDeriv_fun_add (h.contDiff i (n+1)).contDiffAt (h.contDiff j (n+1)).contDiffAt,
    ← iteratedDeriv_const_mul_field,he,real_mul_deriv ((h.contDiff i (n+1)).sub
      (h.contDiff j (n+1))),iteratedDeriv_fun_sub (h.contDiff i n).contDiffAt
        (h.contDiff j n).contDiffAt]

variable {L : ℕ} {σ : ℝ}

private lemma edge_bound {i j : J} (e : S.graph.Adj i j)
    (hσ : 0 < σ) (hg : σ/2 ≤ |S.x i - S.x j|) (n : ℕ) {B : ℝ}
    (hb : ∀ k, ‖iteratedDeriv n (fun u => z u k) 0‖ ≤ B) :
    ‖iteratedDeriv (n+1) (fun u => z u i) 0‖ ≤
      ‖iteratedDeriv (n+1) (fun u => z u j) 0‖ + (n+1:ℝ)*8*B/σ := by
  have hd := congrArg norm (h.step_iterated e n)
  rw [norm_mul,norm_mul,norm_div,Complex.norm_I,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,norm_mul,Complex.norm_natCast,Nat.cast_succ] at hd
  have hh := (norm_sub_le (iteratedDeriv n (fun u => z u i) 0)
    (iteratedDeriv n (fun u => z u j) 0)).trans (add_le_add (hb _) (hb _))
  have hn := hd.le.trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)+1))
  conv_lhs => rw [← add_sub_cancel_right (iteratedDeriv (n+1) (fun u => z u i) 0)
    (iteratedDeriv (n+1) (fun u => z u j) 0)]
  refine (norm_sub_le ..).trans ?_
  rw [add_comm]
  refine add_le_add le_rfl ((le_div_iff₀ hσ).mpr ?_)
  have hq := mul_le_mul_of_nonneg_right hg
    (norm_nonneg (iteratedDeriv (n+1) (fun u => z u i) 0 +
      iteratedDeriv (n+1) (fun u => z u j) 0))
  linarith

theorem iterated_bound (hs : Fintype.card J ≤ L) (hσ : 0 < σ)
    (hg : ∀ ⦃i j⦄, S.graph.Adj i j → σ/2 ≤ |S.x i - S.x j|) (n : ℕ) (i : J) :
    ‖iteratedDeriv n (fun u => z u i) 0‖ ≤ n.factorial * (8*(L:ℝ)/σ)^n := by
  induction n generalizing i with
  | zero =>
    have hz := congrArg norm (h.unit 0 i)
    rw [norm_mul,norm_star,norm_one] at hz
    simp only [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,pow_zero,one_mul]
    nlinarith [norm_nonneg (z 0 i)]
  | succ n ih =>
    let M := (n+1:ℝ)*8*(n.factorial*(8*(L:ℝ)/σ)^n)/σ
    let f := fun j => ‖iteratedDeriv (n+1) (fun u => z u j) 0‖
    have hh : 0 ≤ M := by unfold M; positivity
    have hwalk {j k : J} (p : S.graph.Walk j k) : f j ≤ f k + p.length*M := by
      induction p with
      | nil => simp
      | cons e p hi =>
        rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
        have hl : f _ ≤ f _ + M := h.edge_bound e hσ (hg e) n ih
        linarith
    obtain ⟨p,hp⟩ := S.preconnected.exists_isPath i root
    have hlen : p.length ≤ L := hp.length_lt_natCard.le.trans (by rw [Nat.card_eq_fintype_card]; exact hs)
    have ht := hwalk p
    rw [show f root = 0 by simp [f,h.root_value,iteratedDeriv_const],zero_add] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hlen :
      (p.length:ℝ) ≤ L) hh).trans_eq ?_)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    unfold M
    ring

end Kpz.Yangian.PairSpectrum.Labels
