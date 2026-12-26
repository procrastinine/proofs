import Kpz.ThermalPressure.KernelDouble
import Kpz.ThermalDefect.CutInterchange

/-!
# The overlap of two transported local vectors

Two rows of the same cut can each carry a local vector. The first vector is
read with the two rows in the opposite order, which is done by exchanging
their registers. The overlap is holomorphic in both rapidities as soon as
the exchange is.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Means
variable {d : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype γ] [DecidableEq γ] [Nonempty γ]
  {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {Z : Gate α d} {Y : Gate γ d}
  {W : ∀ n : ℕ, Joint α d (edges n+1)} {W' : ∀ n : ℕ, Joint γ d (edges n+1)} {v : ℕ → Loc d}

lemma gibbs_norm_sq {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}
    (hh : Hᴴ = H) (β : ℝ) (A : Matrix ι ι ℂ) :
    ‖gibbs H β A‖^2 ≤ (gibbs H β (Aᴴ * A)).re := by
  have h := gibbs_cauchy H (1:Matrix ι ι ℂ) A β hh
  rwa [conjTranspose_one,Matrix.one_mul,Matrix.one_mul,gibbs_one H β hh,Complex.one_re,
    one_mul] at h

lemma box_mean (T : Train η Z) (b : Bool) (x : Loc d) :
    Tendsto (fun n => gibbs (T.energy b n) β (siteBox α n x) -
      gibbs (chainH η n) β (inBox n 0 x)) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := x.2
  have hb : ∀ᶠ n in atTop, ‖inBox n 0 x‖ ≤ (d:ℝ)^(2*r+1) * ‖x‖ := by
    filter_upwards [eventually_ge_atTop r] with n hn
    have h' := (show Supported x r from hr).op_norm n 0 (by omega)
    rwa [Nat.cast_zero,neg_zero] at h'
  exact end_limit η β b (fun n => T.local_term (edges n) b)
    (fun n => fixed_central (show Supported x r from hr) n) hb

lemma approximate_mean (T : Train η Z) (h : LocalApproximation η β W v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ‖gibbs (T.energy false n) β (W n) - gibbs (chainH η n) β (inBox n 0 (v m))‖ ≤ ε := by
  have hc := Auxiliary.comparison_nonneg η β T.B
  filter_upwards [h ((ε/2)^2 / (comparison η β T.B + 1)) (by positivity)] with m hm
  filter_upwards [hm,(Metric.tendsto_nhds.mp (box_mean (β:=β) T false (v m))) (ε/2) (by positivity)]
    with n hn hn'
  rw [dist_zero_right] at hn'
  have hs : ‖gibbs (T.energy false n) β (W n - siteBox α n (v m))‖ ≤ ε/2 := by
    refine le_of_sq_le_sq ((gibbs_norm_sq (T.energy_herm _ _) β _).trans ?_) (by positivity)
    refine ((T.local_term (edges n) false).compare η β _).trans ?_
    refine (mul_le_mul_of_nonneg_left hn hc).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ε/2)]
  rw [gibbs_sub] at hs
  calc
    _ = ‖(gibbs (T.energy false n) β (W n) - gibbs (T.energy false n) β (siteBox α n (v m))) +
        (gibbs (T.energy false n) β (siteBox α n (v m)) -
          gibbs (chainH η n) β (inBox n 0 (v m)))‖ := by rw [sub_add_sub_cancel]
    _ ≤ ε/2 + ε/2 := (norm_add_le _ _).trans (add_le_add hs hn'.le)
    _ = ε := by ring

/-- Two series with the same local approximants have the same mean in the limit. -/
lemma common_mean (T : Train η Z) (U : Train η Y) (h : LocalApproximation η β W v)
    (h' : LocalApproximation η β W' v) :
    Tendsto (fun n => gibbs (T.energy false n) β (W n) - gibbs (U.energy false n) β (W' n))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm,hm'⟩ := ((approximate_mean T h (show 0 < ε/3 by positivity)).and
    (approximate_mean U h' (show 0 < ε/3 by positivity))).exists
  filter_upwards [hm,hm'] with n hn hn'
  rw [dist_zero_right,← sub_sub_sub_cancel_right _ _ (gibbs (chainH η n) β (inBox n 0 (v m)))]
  exact ((norm_sub_le _ _).trans (add_le_add hn hn')).trans_lt (by linarith)

omit [Nonempty α] in
lemma full_mean (T : Train η Z) (x : Loc d) (n : ℕ) :
    gibbs (T.energy false n) β (fullSweep Z x n) = gibbs (T.energy true n) β (siteBox α n x) := by
  have hu := Z.Ug_unitary (r:=edges n+1)
  rw [turnBy_gibbs hu.1 β (T.energy false n),turnBy_move hu.2
    (show SemiconjBy _ (T.energy false n) (T.energy true n) from T.slide (edges n))]
  congr 1
  change turnBy _ (Z.Ugᴴ * siteBox α n x * Z.Ug) = _
  have he : Z.Ugᴴ * siteBox α n x * Z.Ug = turnBy (Z.Ug (r:=edges n+1))ᴴ (siteBox α n x) := by
    rw [turnBy,conjTranspose_conjTranspose]
  rw [he,turnBy_restore hu.2]

/-- The mean of a swept observable, read in any train through the approximants. -/
lemma swept_mean (T : Train η Z) (U : Train η Y) {x : Loc d}
    (h : LocalApproximation η β W v) (h' : LocalApproximation η β (fullSweep Y x) v) :
    Tendsto (fun n => gibbs (T.energy false n) β (W n) - gibbs (chainH η n) β (inBox n 0 x))
      atTop (𝓝 0) := by
  have ht := (common_mean T U h h').add (box_mean (β:=β) U true x)
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  rw [full_mean]
  ring

/-- Undoing the left sweep recognizes the vector carried by a series. -/
lemma swept_approximates (T : Train η Z) {A : CutSeries α d} {x : G.form.H}
    (ha : ∀ n, turnBy (Z.Uk (r:=edges n+1) (n+2))ᴴ (A n) = W n) (h : LocalApproximation η β W v)
    (hx : Tendsto (fun m => G.form.embed (v m)) atTop (𝓝 x)) : T.Approximates G A x 0 := by
  apply Train.Approximates.of_dense
  intro ε hε
  obtain ⟨m,hm,hv⟩ := ((h.deviation_bound T ε hε).and
    (Metric.tendsto_nhds.mp hx ε hε)).exists
  rw [dist_comm,dist_eq_norm] at hv
  refine ⟨_,hv.le,?_⟩
  intro δ hδ
  filter_upwards [hm] with n hn
  have he : deviation (T.centre n) β (A n - physicalLeft Z (v m) n) =
      deviation (T.energy false n) β (W n - siteBox α n (v m)) := by
    have hs : turnBy (Z.Uk (r:=edges n+1) (n+2))ᴴ (A n - physicalLeft Z (v m) n) =
        W n - siteBox α n (v m) := by
      rw [physicalLeft,show ∀ U X Y : Joint α d (edges n+1),
        turnBy U (X-Y) = turnBy U X - turnBy U Y from fun U X Y => by
        simp only [turnBy,Matrix.mul_sub,Matrix.sub_mul],turnBy_remove (Z.Uk_unitary _).1,ha]
    rw [deviation,Train.centre,turn_covariance (head_unit Z (n+2)),T.cut_incoming,hs]
    rfl
  rw [Pi.sub_apply,he]
  exact hn.trans (by linarith)

end Means

section Crossed
variable {d n r : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype γ] [DecidableEq γ] [Nonempty γ]

/-- An observable on the right of one row and on the left of the other. -/
def crossed (r : ℕ) (F F' B B' : Term α d) (X : Joint α d (edges n+1)) : Joint α d (edges n+1) :=
  run (headRun r n) F * (run (tailRun r n).reverse B' * X * run (tailRun r n) F') *
    run (headRun r n).reverse B

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma run_first (l : List (Fin n)) (X : Term α d) : run l (gA γ X) = eA2 γ (run l X) := by
  rw [run,run,map_list_prod,List.map_map]
  congr 2
  funext i
  exact thA_gA i X

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma run_second (l : List (Fin n)) (X : Term γ d) : run l (gB α X) = eB2 α (run l X) := by
  rw [run,run,map_list_prod,List.map_map]
  congr 2
  funext i
  exact thA_gB i X

omit [NeZero d] [Nonempty α] in
lemma run_ul (Z : Gate α d) (l : List (Fin n)) : run l Z.R = Z.Ul l := rfl

private lemma absorb_far {ι : Type} [Fintype ι] [DecidableEq ι] {U V X : Matrix ι ι ℂ}
    (hv : V * Vᴴ = 1) (h : Commute V X) : turnBy (U * V) X = turnBy U X := by
  rw [← turnBy_comp,turn_fixed hv h]

lemma head_far (Z : Gate α d) (hn : r ≤ n) : Z.Uk (r:=edges n+1) (n+2) =
    run (headRun r n) Z.R * Z.Ul (lk (edges n+1) (n+1-r)) := by
  have hs : n+2 = (n+1-r) + (r+1) := by omega
  rw [show Z.Uk (r:=edges n+1) (n+2) = Z.Pk (n+1-r) (r+1) * Z.Uk (n+1-r) by
    rw [← Z.Uk_add,← hs],pk_run,Gate.Uk_eq_Ul]
  rfl

lemma far_sites {i j : Fin (edges n+1)} (hi : i ∈ lk (edges n+1) (n+1-r))
    (hj : j ∈ tailRun r n) : i ≠ j := by
  have h₁ := lk_lt _ i hi
  have h₂ := (lr_mem _ j (List.mem_reverse.mp hj)).1
  intro h
  subst h
  omega

/-- The outer row is the first factor of the register. -/
lemma near_first (R : Gate α d) (S : Gate γ d) {A : Obs d (edges n+1)} (hA : Central n r A)
    (hn : r ≤ n) :
    turnBy (eA2 γ (R.Uk (n+2))) (eB2 α (turnBy (tailRow S (n+2))ᴴ (siteHom γ _ A))) =
      crossed r (gA γ R.R) (gB α S.R) (gA γ R.Rᴴ) (gB α S.Rᴴ) (siteHom _ _ A) := by
  let l := lk (edges n+1) (n+1-r)
  let t := tailRun r n
  have h₁ : Commute (eA2 γ (R.Ul l)) (eB2 α (S.Ul t)) :=
    rows_commute R S l t fun i hi j hj => far_sites hi hj
  have h₂ : Commute (eA2 γ (R.Ul l)) (siteHom (α × γ) _ A) := by
    rw [← eA2_site]
    exact (list_commutes R l fun i hi => hA.2 i (lk_lt _ i hi)).map (eA2 γ)
  have hu : eB2 α (S.Ul t) * (eB2 α (S.Ul t))ᴴ = 1 := by
    rw [← eB2_conjTranspose,← map_mul,(S.Ul_unitary t).2,map_one]
  have h₃ : Commute (eA2 γ (R.Ul l)) (eB2 α (S.Ul t))ᴴ :=
    (comm_conjTranspose_of_unitary hu h₁.symm).symm
  have hv : eA2 γ (R.Ul l) * (eA2 γ (R.Ul l))ᴴ = 1 := by
    rw [← eA2_conjTranspose,← map_mul,(R.Ul_unitary l).2,map_one]
  have hx : eB2 α (turnBy (tailRow S (n+2))ᴴ (siteHom γ _ A)) =
      (eB2 α (S.Ul t))ᴴ * siteHom _ _ A * eB2 α (S.Ul t) := by
    rw [near_tail S hA hn,run_ul,turnBy,conjTranspose_conjTranspose,map_mul,map_mul,
      eB2_conjTranspose,eB2_site]
  rw [hx,head_far R hn,map_mul,absorb_far hv ((h₃.mul_right h₂).mul_right h₁),turnBy,crossed,
    run_first,run_first,run_second,run_second,← eA2_conjTranspose,← eB2_conjTranspose,
    ← run_ul,run_star,run_star]

/-- The outer row is the second factor of the register. -/
lemma near_second (R : Gate α d) (S : Gate γ d) {A : Obs d (edges n+1)} (hA : Central n r A)
    (hn : r ≤ n) :
    turnBy (eB2 α (S.Uk (n+2))) (eA2 γ (turnBy (tailRow R (n+2))ᴴ (siteHom α _ A))) =
      crossed r (gB α S.R) (gA γ R.R) (gB α S.Rᴴ) (gA γ R.Rᴴ) (siteHom _ _ A) := by
  let l := lk (edges n+1) (n+1-r)
  let t := tailRun r n
  have h₁ : Commute (eB2 α (S.Ul l)) (eA2 γ (R.Ul t)) :=
    (rows_commute R S t l fun i hi j hj => (far_sites hj hi).symm).symm
  have h₂ : Commute (eB2 α (S.Ul l)) (siteHom (α × γ) _ A) := by
    rw [← eB2_site]
    exact (list_commutes S l fun i hi => hA.2 i (lk_lt _ i hi)).map (eB2 α)
  have hu : eA2 γ (R.Ul t) * (eA2 γ (R.Ul t))ᴴ = 1 := by
    rw [← eA2_conjTranspose,← map_mul,(R.Ul_unitary t).2,map_one]
  have h₃ : Commute (eB2 α (S.Ul l)) (eA2 γ (R.Ul t))ᴴ :=
    (comm_conjTranspose_of_unitary hu h₁.symm).symm
  have hv : eB2 α (S.Ul l) * (eB2 α (S.Ul l))ᴴ = 1 := by
    rw [← eB2_conjTranspose,← map_mul,(S.Ul_unitary l).2,map_one]
  have hx : eA2 γ (turnBy (tailRow R (n+2))ᴴ (siteHom α _ A)) =
      (eA2 γ (R.Ul t))ᴴ * siteHom _ _ A * eA2 γ (R.Ul t) := by
    rw [near_tail R hA hn,run_ul,turnBy,conjTranspose_conjTranspose,map_mul,map_mul,
      eA2_conjTranspose,eA2_site]
  rw [hx,head_far S hn,map_mul,absorb_far hv ((h₃.mul_right h₂).mul_right h₁),turnBy,crossed,
    run_first,run_first,run_second,run_second,← eA2_conjTranspose,← eB2_conjTranspose,
    ← run_ul,run_star,run_star]

lemma Observables.crossed {F F' B B' : ℂ → ℂ → Term α d} (hf : StripField F) (hf' : StripField F')
    (hb : StripField B) (hb' : StripField B') {X : ∀ n, Joint α d (edges n+1)}
    (hx : ∃ M, ∀ n, ‖X n‖ ≤ M) :
    Observables (fun n w z => Kernel.crossed r (F w z) (F' w z) (B w z) (B' w z) (X n)) := by
  have h₁ := Observables.run (r:=r+1) hf (l:=headRun r) fun _ => headRun_length
  have h₂ := Observables.run (r:=r+1) hb (l:=fun n => (headRun r n).reverse)
    fun _ => by rw [List.length_reverse]; exact headRun_length
  have h₃ := Observables.run (r:=r+1) hb' (l:=fun n => (tailRun r n).reverse)
    fun _ => by rw [List.length_reverse]; exact tailRun_length
  have h₄ := Observables.run (r:=r+1) hf' (l:=tailRun r) fun _ => tailRun_length
  exact (h₁.mul ((h₃.mul (Observables.fixed hx)).mul h₄)).mul h₂

end Crossed
end Kpz.ThermalPressure.Kernel
