module

public import Kpz.Profile.WaveSpherePotential

/-!
# Limits of normalized factorizations

Real, unimodular factorizations are preserved by uniform limits of
their analytic factors. In applications only the input products are
initially known to converge. The interior estimates then make the
output products Cauchy on a smaller disk.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.Sphere

open Steps

namespace Frame

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r t L δ : ℝ}
  {A : Frame ι r} {B : Frame ι t}

/-- The smaller disk contains the spectral endpoints zero and two.
Cauchy's estimate controls the current from a uniform error there. -/
theorem derivative_distance (hr : 3/2 ≤ r) (ht : 3/2 ≤ t)
    (he : ∀ q ∈ disk (3/2), ‖A.val q-B.val q‖ ≤ δ) :
    ‖deriv A.val 0-deriv B.val 0‖ ≤ 4*δ := by
  have hs : Metric.closedBall (0:ℂ) (1/4) ⊆ disk (3/2) := by
    intro q hq
    rw [Metric.mem_closedBall,dist_zero_right] at hq
    exact mem_disk.mpr ((norm_sub_le _ _).trans_lt (by rw [norm_one]; linarith))
  have hd : DifferentiableOn ℂ (A.val-B.val) (closure (Metric.ball (0:ℂ) (1/4))) := by
    intro q hq
    have hm := mem_disk.mp (hs (Metric.closure_ball_subset_closedBall hq))
    exact ((A.hol q (mem_disk.mpr (hm.trans_le hr))).sub
      (B.hol q (mem_disk.mpr (hm.trans_le ht)))).differentiableWithinAt
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/4)
    hd.diffContOnCl (fun q hq => he q (hs (Metric.sphere_subset_closedBall hq)))
  rw [deriv_sub (A.hol _ (zero_mem_disk (by linarith))) (B.hol _ (zero_mem_disk (by linarith)))] at hh
  linarith only [hh]

/-- The inverse of the limiting normalized frame is obtained from
its forward product by taking the adjoint at a conjugate point. -/
theorem of_uniform_limit {A : ℕ → Frame ι r} {F : ℂ → Mat ι} (ht : 1 < t) (hr : t ≤ r)
    (ha : ∀ᶠ m in atTop, (A m).RealForm ∧ (A m).Special)
    (hu : TendstoUniformlyOn (fun m => (A m).val) F atTop (disk t)) :
    ∃ B : Frame ι t, B.val = F ∧ B.RealForm ∧ B.Special := by
  have hsub : disk t ⊆ disk r := fun _ h => mem_disk.mpr ((mem_disk.mp h).trans_le hr)
  have ho : IsOpen (disk t) := Metric.isOpen_ball
  have hd : Hol t F := by
    have hm : ∀ m, DifferentiableOn ℂ (A m).val (disk t) :=
      fun m q hq => ((A m).hol q (hsub hq)).differentiableWithinAt
    exact fun q hq => (hu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hm) ho).differentiableAt (ho.mem_nhds hq)
  have h₀ : F 0 = 1 := tendsto_nhds_unique (hu.tendsto_at (zero_mem_disk ht))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (A m).base.symm))
  have hleft : ∀ q ∈ disk t, (F (conj q))ᴴ * F q = 1 := by
    intro q hq
    have hx := (hu.tendsto_at (conj_mem_disk hq)).star.mul (hu.tendsto_at hq)
    apply tendsto_nhds_unique hx
    apply tendsto_const_nhds.congr'
    filter_upwards [ha] with m hm
    change (1:Mat ι) = ((A m).val (conj q))ᴴ * (A m).val q
    rw [hm.1 _ (hsub hq),(A m).left _ (hsub hq)]
  let B : Frame ι t := {
    val := F
    rev := fun q => (F (conj q))ᴴ
    hol := hd
    hol_rev := fun _ hq => differentiableAt_star_conj_iff.mpr (hd _ (conj_mem_disk hq))
    base := h₀
    left := hleft }
  refine ⟨B,rfl,fun _ _ => rfl,?_⟩
  intro q hq
  have hc : Continuous (fun a : Mat ι => a.det) := continuous_id.matrix_det
  have hx := (hc.tendsto (F q)).comp (hu.tendsto_at hq)
  apply tendsto_nhds_unique hx
  apply tendsto_const_nhds.congr'
  filter_upwards [ha] with m hm
  exact (hm.2 _ (hsub hq)).symm

variable {Aₙ : ℕ → Frame ι r} {F : ℂ → Mat ι} {e : ℕ → ℝ} {p : ℕ → Prop}

theorem uniform_of_rate (he : Tendsto e atTop (𝓝 0)) (hp : ∀ᶠ m in atTop, p m)
    (h : ∀ m, p m → ∀ q ∈ disk t, ‖(Aₙ m).val q-F q‖ ≤ e m) :
    TendstoUniformlyOn (fun m => (Aₙ m).val) F atTop (disk t) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hp,he.eventually (gt_mem_nhds hε)] with m hm hε'
  intro q hq
  rw [dist_comm,dist_eq_norm]
  exact (h _ hm _ hq).trans_lt hε'

theorem complete (ht : 1 < t) (hr : t ≤ r)
    (he : Tendsto e atTop (𝓝 0)) (hp : ∀ᶠ m in atTop, p m)
    (ha : ∀ m, p m → (Aₙ m).RealForm ∧ (Aₙ m).Special)
    (h : ∀ m, p m → ∀ l, p l → ∀ q ∈ disk t, ‖(Aₙ m).val q-(Aₙ l).val q‖ ≤ e m+e l) :
    ∃ B : Frame ι t, B.RealForm ∧ B.Special ∧
      ∀ m, p m → ∀ q ∈ disk t, ‖(Aₙ m).val q-B.val q‖ ≤ e m := by
  let f := fun q => limUnder atTop (fun m => (Aₙ m).val q)
  have hc : ∀ q ∈ disk t, Tendsto (fun m => (Aₙ m).val q) atTop (𝓝 (f q)) := by
    intro q hq
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k,hk⟩ := eventually_atTop.mp (hp.and
      (he.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))))
    refine ⟨k,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (h i (hk i hi).1 j (hk j hj).1 q hq).trans_lt
      (by linarith only [(hk i hi).2,(hk j hj).2])
  have hu : ∀ m, p m → ∀ q ∈ disk t, ‖(Aₙ m).val q-f q‖ ≤ e m := by
    intro m hm q hq
    have hh := (tendsto_const_nhds (x := (Aₙ m).val q)).sub (hc q hq)
    have hx := he.const_add (e m)
    rw [add_zero] at hx
    exact le_of_tendsto_of_tendsto hh.norm hx (hp.mono fun l hl => h _ hm _ hl _ hq)
  obtain ⟨B,hB,h₁,h₂⟩ := of_uniform_limit ht hr (hp.mono ha)
    (uniform_of_rate he hp hu)
  exact ⟨B,h₁,h₂,by rw [hB]; exact hu⟩

/-- A normalized product around a rectangle. The input products come
from its bottom and left edges. The outputs are on the right and top. -/
structure Rectangle (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) where
  P : Frame ι r
  Q : Frame ι r
  R : Frame ι r
  S : Frame ι r
  exchange : Exchange P Q R S
  bottom : P.RealForm ∧ P.Special
  left : Q.RealForm ∧ Q.Special
  right : R.RealForm ∧ R.Special
  top : S.RealForm ∧ S.Special

namespace Rectangle

variable [Nonempty ι] {X Y : Rectangle ι r}

/-- A uniform bound on the incoming products and their inverses. -/
def Bounded (X : Rectangle ι r) (L : ℝ) := X.P.BoundedBy 10 L ∧ X.Q.BoundedBy 10 L

theorem compare (hr : 10 < r) (hd : 0 ≤ δ) (hL : 1 ≤ L)
    (hx : X.Bounded L) (hy : Y.Bounded L)
    (hp : X.P.Within Y.P 2 δ) (hq : X.Q.Within Y.Q 2 δ) :
    X.R.Within Y.R (3/2) (16*L^7*δ) ∧ X.S.Within Y.S (3/2) (16*L^7*δ) := by
  have hs : 1 < (3/2:ℝ) := by norm_num
  have hr' : 3/2 < r := by linarith
  have h₀ := zero_le_one.trans hL
  have hleft := Y.exchange.apriori hr Y.right.1 Y.top.1 hL hy.1 hy.2
  have hb : 0 ≤ 8 / (2-3/2) * L^5 * δ := by positivity
  have he : 8 / (2-3/2) * L^5 * δ * L^2 = 16*L^7*δ := by ring
  constructor
  · intro q h
    have hv := Y.exchange.swap.relative_error X.exchange.swap hr hL hd hy.2 hy.1 hx.2 hx.1
      Y.bottom.1 X.bottom.1 Y.top.1 Y.right.1 X.top.1 X.right.1 hq hp hs.le (by norm_num) h
    exact (X.R.val_distance Y.R (mem_disk.mpr (h.trans_lt hr')) hb hv
      (hleft.1 q (h.trans (by norm_num))).1).trans_eq he
  intro q h
  have hv := Y.exchange.relative_error X.exchange hr hL hd hy.1 hy.2 hx.1 hx.2
    Y.left.1 X.left.1 Y.right.1 Y.top.1 X.right.1 X.top.1 hp hq hs.le (by norm_num) h
  exact (X.S.val_distance Y.S (mem_disk.mpr (h.trans_lt hr')) hb hv
    (hleft.2 q (h.trans (by norm_num))).1).trans_eq he

theorem potential_compare (hr : 10 < r) (hd : 0 ≤ δ) (hL : 1 ≤ L)
    (hx : X.Bounded L) (hy : Y.Bounded L)
    (hp : X.P.Within Y.P 2 δ) (hq : X.Q.Within Y.Q 2 δ) :
    ‖X.P.potential X.R - Y.P.potential Y.R‖ ≤ 4*(1+16*L^7)*δ := by
  have ht : 3/2 ≤ r := by linarith
  have hh := (compare hr hd hL hx hy hp hq).1
  have h₁ := derivative_distance (A := X.P) (B := Y.P) ht ht
    (fun _ h => hp _ ((mem_disk.mp h).le.trans (by norm_num)))
  have h₂ := derivative_distance (A := X.R) (B := Y.R) ht ht
    (fun _ h => hh _ (mem_disk.mp h).le)
  rw [potential,potential,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

variable {U : ℕ → Rectangle ι r} {P Q : ℂ → Mat ι}

/-- Error of both inputs relative to two prescribed functions. -/
def Approximates (X : Rectangle ι r) (P Q : ℂ → Mat ι) (δ : ℝ) :=
  ∀ q : ℂ, ‖q-1‖ ≤ 2 → ‖X.P.val q-P q‖ ≤ δ ∧ ‖X.Q.val q-Q q‖ ≤ δ

omit [Nonempty ι] in
private lemma inputs (hx : X.Approximates P Q δ) (hy : Y.Approximates P Q L) :
    X.P.Within Y.P 2 (δ+L) ∧ X.Q.Within Y.Q 2 (δ+L) := by
  constructor
  · intro q hq
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P q) _).trans
      (add_le_add (hx q hq).1 ?_)
    rw [norm_sub_rev]
    exact (hy q hq).1
  intro q hq
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q q) _).trans
    (add_le_add (hx q hq).2 ?_)
  rw [norm_sub_rev]
  exact (hy q hq).2

/-- Output errors and potential error at a single observation point. -/
def Errors (X : Rectangle ι r) (Y : Rectangle ι (3/2)) (L δ : ℝ) :=
  (∀ q ∈ disk (3/2), ‖X.R.val q-Y.R.val q‖ ≤ 16*L^7*δ) ∧
  (∀ q ∈ disk (3/2), ‖X.S.val q-Y.S.val q‖ ≤ 16*L^7*δ) ∧
  ‖X.P.potential X.R - Y.P.potential Y.R‖ ≤ 4*(1+16*L^7)*δ

/-- Existence of normalized factors for a limit of rectangle inputs.
The estimates do not require a smallness condition on the errors. -/
theorem closed (hr : 10 < r) (hL : 1 ≤ L) (he : Tendsto e atTop (𝓝 0))
    (hn : ∀ m, 0 ≤ e m) (hp : ∀ᶠ m in atTop, p m)
    (hb : ∀ m, p m → (U m).Bounded L)
    (ha : ∀ m, p m → (U m).Approximates P Q (e m)) :
    ∃ Y : Rectangle ι (3/2), Y.P.val = P ∧ Y.Q.val = Q ∧
      ∀ m, p m → (U m).Errors Y L (e m) := by
  let err := fun m => 16*L^7*e m
  have hδ : Tendsto err atTop (𝓝 0) := by simpa [err] using he.const_mul (16*L^7)
  have ht : 1 < (3/2:ℝ) := by norm_num
  have hr' : 3/2 ≤ r := by linarith
  have hsub : ∀ q ∈ disk (3/2), ‖q-1‖ ≤ 2 :=
    fun _ h => (mem_disk.mp h).le.trans (by norm_num)
  have h₀ : ∀ m, p m → ∀ l, p l → (U m).R.Within (U l).R (3/2) (err m+err l) ∧
      (U m).S.Within (U l).S (3/2) (err m+err l) := by
    intro m hm l hl
    have hh := inputs (ha _ hm) (ha _ hl)
    have hv := compare hr (add_nonneg (hn m) (hn l)) hL (hb _ hm) (hb _ hl) hh.1 hh.2
    rwa [mul_add] at hv
  obtain ⟨R,hR,hR',hrate⟩ := complete (Aₙ := fun m => (U m).R) ht hr' hδ hp
    (fun m _ => (U m).right)
    (fun m hm l hl q hq => (h₀ m hm l hl).1 q (mem_disk.mp hq).le)
  obtain ⟨S,hS,hS',hsrate⟩ := complete (Aₙ := fun m => (U m).S) ht hr' hδ hp
    (fun m _ => (U m).top)
    (fun m hm l hl q hq => (h₀ m hm l hl).2 q (mem_disk.mp hq).le)
  have hP := uniform_of_rate (Aₙ := fun m => (U m).P) (F := P) he hp
    (fun m hm q hq => (ha _ hm _ (hsub q hq)).1)
  have hQ := uniform_of_rate (Aₙ := fun m => (U m).Q) (F := Q) he hp
    (fun m hm q hq => (ha _ hm _ (hsub q hq)).2)
  obtain ⟨G,hG,hG',hG''⟩ := of_uniform_limit ht hr' (Eventually.of_forall fun m => (U m).bottom) hP
  obtain ⟨H,hH,hH',hH''⟩ := of_uniform_limit ht hr' (Eventually.of_forall fun m => (U m).left) hQ
  have hRu := uniform_of_rate (Aₙ := fun m => (U m).R) hδ hp hrate
  have hSu := uniform_of_rate (Aₙ := fun m => (U m).S) hδ hp hsrate
  have hx : Exchange G H R S := by
    intro q z hq hz hqz
    rw [hG,hH]
    have h₁ := (hRu.tendsto_at hz).mul (hP.tendsto_at hq)
    have h₂ := (hSu.tendsto_at hq).mul (hQ.tendsto_at hz)
    have hq' := mem_disk.mpr ((mem_disk.mp hq).trans_le hr')
    have hz' := mem_disk.mpr ((mem_disk.mp hz).trans_le hr')
    exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun m =>
      (U m).exchange q z hq' hz' hqz)) h₂
  let Y : Rectangle ι (3/2) :=
    ⟨G,H,R,S,hx,⟨hG',hG''⟩,⟨hH',hH''⟩,⟨hR,hR'⟩,⟨hS,hS'⟩⟩
  refine ⟨Y,hG,hH,fun m hm => ⟨hrate m hm,hsrate m hm,?_⟩⟩
  have hx₁ := derivative_distance (A := (U m).P) (B := G) hr' le_rfl
    (fun q hq => by rw [hG]; exact (ha m hm _ (hsub q hq)).1)
  have hx₂ := derivative_distance (A := (U m).R) (B := R) hr' le_rfl (hrate m hm)
  change ‖(U m).P.potential (U m).R - G.potential R‖ ≤ _
  rw [potential,potential,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hx₁ hx₂).trans_eq (by unfold err; ring))

end Rectangle

end Frame
end Kpz.Profile.Sphere
