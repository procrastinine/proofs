module

public import Kpz.Profile.WaveSphereProduct

/-!
# Convergence of the products on an incoming axis

At an old vertex one compares adjacent levels directly. For a new
vertex one also multiplies by a single short link. The resulting
relative errors are summable, which bounds the products uniformly
and gives Hölder control of their limit.
-/

@[expose] public section

noncomputable section

open Real Matrix Filter Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Topology Matrix.Norms.L2Operator ProbabilityTheory

namespace Kpz.Profile.Sphere

open Steps Kpz.Profile.Sphere.Dyadic

namespace Dyadic

variable {i j k m N : ℕ} {γ r s t : ℝ}

lemma index_node (m i : ℕ) : index m (node m i) = i := by
  rw [index,node,mul_div_cancel_right₀ _ (step_pos m).ne',Nat.floor_natCast]

lemma index_loc (m : ℕ) (hs : 0 ≤ s) :
    node m (index m s) ≤ s ∧ s < node m (index m s + 1) := by
  rw [node,node,Nat.cast_add,Nat.cast_one,← le_div_iff₀ (step_pos m),
    ← div_lt_iff₀ (step_pos m)]
  exact (Nat.floor_eq_iff (div_nonneg hs (step_pos m).le)).mp rfl

lemma index_le (m : ℕ) (hs : 0 ≤ s) (hs' : s ≤ (N:ℝ)) :
    index m s ≤ N*2^m := node_le_iff.mp ((index_loc m hs).1.trans hs')

lemma index_next (m : ℕ) (hs : 0 ≤ s) :
    index (m+1) s = 2 * index m s ∨ index (m+1) s = 2 * index m s + 1 := by
  have ha := index_loc m hs
  have hb := index_loc (m+1) hs
  have hc : 2 * index m s < index (m+1) s + 1 := by
    apply lt_of_not_ge
    intro h
    have he := node_mono (m+1) h
    rw [node_twice] at he
    exact (not_lt_of_ge (he.trans ha.1)) hb.2
  have hd : index (m+1) s < 2 * (index m s + 1) := by
    apply lt_of_not_ge
    intro h
    have he := node_mono (m+1) h
    rw [node_twice] at he
    exact (not_lt_of_ge (he.trans hb.1)) ha.2
  omega

lemma index_near (m : ℕ) (hs : 0 ≤ s) (ht : s ≤ t) (hh : t-s ≤ step m) :
    index m t = index m s ∨ index m t = index m s + 1 := by
  have ha := index_loc m hs
  have hb := index_loc m (hs.trans ht)
  have hc : index m s < index m t + 1 := by
    apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge (((node_mono m h).trans ha.1).trans ht)) hb.2
  have hd : index m t < index m s + 1 + 1 := by
    apply lt_of_not_ge
    intro h
    have he := (node_mono m h).trans hb.1
    rw [node_next] at he
    linarith [ha.2]
  omega

lemma step_anti : Antitone step :=
  fun _ _ ht => pow_le_pow_of_le_one (by norm_num) (by norm_num) ht

lemma ratio {γ : ℝ} (m : ℕ) : step (m+1)^γ = step m^γ * ((1/2:ℝ)^γ) := by
  rw [step,step,pow_succ,Real.mul_rpow (by positivity) (by norm_num)]

lemma bounded_products {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ℕ → E} {A K : ℝ} (hg : 0 < γ) (hA : 0 < A) (hK : 0 < K)
    (hb : 1+‖F k‖ ≤ A)
    (hf : ∀ m ≥ k, ‖F (m+1)-F m‖ ≤ K * (step m^γ-step (m+1)^γ) * (1+‖F m‖)) :
    let B := A * Real.exp K
    ‖limUnder atTop F‖ ≤ B ∧ ∀ m ≥ k,
      ‖F m‖ ≤ B ∧ ‖F m-limUnder atTop F‖ ≤ K*B*step m^γ := by
  intro B
  have hp : 0 < B := by unfold B; positivity
  have hle : ∀ m, 0 ≤ step m^γ := fun m => Real.rpow_nonneg (step_pos _).le _
  have hstep : ∀ m, 0 ≤ step m^γ-step (m+1)^γ := fun m =>
    sub_nonneg.mpr (Real.rpow_le_rpow (step_pos _).le (step_anti (Nat.le_succ m)) hg.le)
  have hu : ∀ m ≥ k, (1+‖F m‖) * Real.exp (K*step m^γ) ≤ B := by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base =>
      apply mul_le_mul hb _ (Real.exp_pos _).le hA.le
      exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hK.le
        (Real.rpow_le_one (step_pos _).le (step_le _) hg.le))
    | succ i hi ih =>
      let d := K * (step i^γ-step (i+1)^γ)
      have hx : 1+‖F (i+1)‖ ≤ (d+1)*(1+‖F i‖) := by
        unfold d
        linarith only [norm_sub_norm_le (F (i+1)) (F i),hf i hi]
      calc
        _ ≤ (Real.exp d * (1+‖F i‖)) * Real.exp (K*step (i+1)^γ) :=
          mul_le_mul_of_nonneg_right (hx.trans
            (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))) (Real.exp_pos _).le
        _ = (1+‖F i‖)*Real.exp (K*step i^γ) := by
          rw [mul_comm (Real.exp d),mul_assoc,← Real.exp_add]
          congr 2
          unfold d
          ring
        _ ≤ _ := ih
  have hx : ∀ m ≥ k, 1+‖F m‖ ≤ B := by
    intro m hm
    exact (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
      (mul_nonneg hK.le (hle _)))).trans (hu m hm)
  have hy : ∀ i ≥ k, ∀ j ≥ i, dist (F i) (F j) ≤ K*B*(step i^γ-step j^γ) := by
    intro i hi j hj
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      have he := (hf l (hi.trans hl)).trans (mul_le_mul_of_nonneg_left (hx _ (hi.trans hl))
        (mul_nonneg hK.le (hstep l)))
      rw [← dist_eq_norm,dist_comm] at he
      exact (dist_triangle _ (F l) _).trans (by linarith only [he,ih])
  have hy' : ∀ i ≥ k, ∀ j ≥ i, dist (F i) (F j) ≤ K*B*step i^γ := by
    intro i hi j hj
    exact (hy i hi j hj).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (hle j)) (by positivity))
  have ht : Tendsto F atTop (𝓝 (limUnder atTop F)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hz : Tendsto (fun i => K*B*step i^γ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (power_zero hg).const_mul (K*B)
    obtain ⟨i,hi,h⟩ := ((eventually_ge_atTop k).and
      (hz.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
    refine ⟨i,fun m hm j hj => ?_⟩
    exact (dist_triangle_left _ _ (F i)).trans_lt
      (by linarith only [hy' i hi m hm,hy' i hi j hj,h])
  have hm : ∀ m ≥ k, ‖F m‖ ≤ B := fun m h => (le_add_of_nonneg_left zero_le_one).trans (hx m h)
  refine ⟨le_of_tendsto ht.norm (eventually_atTop.mpr ⟨k,hm⟩),fun m h => ⟨hm m h,?_⟩⟩
  rw [← dist_eq_norm]
  exact le_of_tendsto (tendsto_const_nhds.dist ht) (eventually_atTop.mpr ⟨m,hy' m h⟩)

end Dyadic

namespace Path

variable {Ω : Type*} {n i k m N : ℕ} {γ s t : ℝ} {q : ℂ}
  {X : Path Ω n} {C : Clifford n} {ω : Ω}

private def Fine (X : Path Ω n) (C : Clifford n) (ω : Ω) (γ : ℝ) (N m : ℕ) : Prop :=
  (∀ i < N*2^m, dist ((X.mesh m ω).x i) ((X.mesh m ω).x (i+1)) ≤ step m^γ) ∧
  ∀ i ≤ N*2^m, ∀ q : ℂ, ‖q-1‖ ≤ 10 →
    ‖X.product C (m+1) (2*i) ω q - X.product C m i ω q‖ ≤ 6*step m^γ

def axis (X : Path Ω n) (C : Clifford n) (ω : Ω) (s : ℝ) (q : ℂ) :=
  limUnder atTop (fun m => X.product C m (index m s) ω q)

private lemma Fine.edge (h : Fine X C ω γ N m) (hi : i < N*2^m) (hq : ‖q-1‖ ≤ 10) :
    ‖X.product C m (i+1) ω q - X.product C m i ω q‖ ≤
      1000000 * step m^γ * ‖X.product C m i ω q‖ := by
  let U := X.product C m i ω q
  let a := X.mesh m ω
  rw [product_succ]
  change ‖small C (a.x i) (a.x (i+1)) q * U - U‖ ≤ _
  rw [show small C (a.x i) (a.x (i+1)) q * U - U =
    increment C (a.x i) (a.x (i+1)) q * U by rw [increment,sub_mul,one_mul]]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((increment_norm C (a.unit _) (a.unit _) (hq.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (h.1 _ hi) (by norm_num))) (norm_nonneg _))

private lemma Fine.next (hm : Fine X C ω γ N m) (hm' : Fine X C ω γ N (m+1))
    (hg : 0 < γ) (hs : s ∈ Icc (0:ℝ) N) (hq : ‖q-1‖ ≤ 10) :
    let U := fun m => X.product C m (index m s) ω q
    ‖U (m+1)-U m‖ ≤ 10000000 * step m^γ * (1+‖U m‖) := by
  intro U
  let V := X.product C (m+1) (2*index m s) ω q
  have hb : ‖V-U m‖ ≤ 6*step m^γ := hm.2 _ (index_le _ hs.1 hs.2) q hq
  have hp : 0 ≤ step m^γ := Real.rpow_nonneg (step_pos m).le _
  have hl : step m^γ ≤ 1 := Real.rpow_le_one (step_pos _).le (step_le m) hg.le
  have ht : ‖U (m+1)-V‖ ≤ 1000000 * step m^γ * ‖V‖ := by
    unfold U
    rcases index_next m hs.1 with h|h
    · rw [h]
      change ‖V-V‖ ≤ _
      rw [sub_self,norm_zero]
      positivity
    have hz : 2*index m s < N*2^(m+1) := by
      have hw := index_le (m+1) hs.1 hs.2
      rw [h] at hw
      exact Nat.lt_of_succ_le hw
    rw [h]
    refine (hm'.edge hz hq).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (step_pos _).le (step_anti (Nat.le_succ m)) hg.le)
        (by norm_num)) (norm_nonneg _)
  have hv : ‖V‖ ≤ ‖U m‖+6 := by linarith only [norm_sub_norm_le V (U m),hb,hl]
  refine (norm_sub_le_norm_sub_add_norm_sub _ V _).trans ?_
  have hx := ht.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  linarith only [hx,hb,hp,mul_nonneg hp (norm_nonneg (U m))]

private lemma Fine.bounds (hg : 0 < γ) (hf : ∀ m ≥ k, Fine X C ω γ N m) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
    ∀ s ∈ Icc (0:ℝ) N, ∀ q : ℂ, ‖q-1‖ ≤ 10 →
      ‖X.axis C ω s q‖ ≤ B ∧ ∀ m ≥ k,
        ‖X.product C m (index m s) ω q‖ ≤ B ∧
        ‖X.product C m (index m s) ω q-X.axis C ω s q‖ ≤ D*step m^γ := by
  let K := 10000000 / (1-(1/2:ℝ)^γ)
  let A := 1+(3000000:ℝ)^(N*2^k)
  let B := A * Real.exp K
  have hK : 0 < K := div_pos (by norm_num)
    (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hg))
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,K*B,hB,by positivity,?_⟩
  intro s hs q hq
  refine bounded_products (F := fun m => X.product C m (index m s) ω q) hg hA hK ?_ ?_
  · exact add_le_add_right ((run_norm C _ _ (hq.trans (by norm_num))).trans
      (pow_le_pow_right₀ (by norm_num) (index_le _ hs.1 hs.2))) _
  intro m hm
  refine ((hf m hm).next (hf _ (Nat.le_succ_of_le hm)) hg hs hq).trans_eq ?_
  rw [ratio,← one_mul (step m^γ),← mul_assoc, mul_one]
  have he : K*(1-(1/2:ℝ)^γ) = 10000000 := div_mul_cancel₀ _ (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) hg)).ne'
  conv_lhs => rw [← he]
  ring

private lemma Fine.spatial {B : ℝ} (hm : Fine X C ω γ N m) (hs : s ∈ Icc (0:ℝ) N)
    (ht : t ∈ Icc (0:ℝ) N) (hq : ‖q-1‖ ≤ 10) (hd : t-s ≤ step m) (hst : s ≤ t)
    (hb : ‖X.product C m (index m s) ω q‖ ≤ B) :
    ‖X.product C m (index m t) ω q-X.product C m (index m s) ω q‖ ≤
      1000000*step m^γ * B := by
  rcases index_near m hs.1 hst hd with he|he
  · rw [he,sub_self,norm_zero]
    have := (norm_nonneg _).trans hb
    have := step_pos m
    positivity
  have hi : index m s < N*2^m := by
    have hx := index_le m ht.1 ht.2
    rw [he] at hx
    exact Nat.lt_of_succ_le hx
  rw [he]
  have := step_pos m
  exact (hm.edge hi hq).trans (mul_le_mul_of_nonneg_left hb (by positivity))

/-- Successive-level errors at the old vertices and bounds on
individual edges suffice for the boundary hypotheses of the grid
convergence theorem. -/
theorem axis_regular {S : ℝ} (hg : 0 < γ) (hN : S+1 ≤ (N:ℝ))
    (he : ∀ᶠ m in atTop, ∀ i < N*2^m, dist ((X.mesh m ω).x i)
      ((X.mesh m ω).x (i+1)) ≤ step m^γ)
    (hp : ∀ᶠ m in atTop, ∀ i ≤ N*2^m, ∀ q : ℂ, ‖q-1‖ ≤ 10 →
      ‖X.product C (m+1) (2*i) ω q-X.product C m i ω q‖ ≤ 6*step m^γ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, Regular (X.axis C ω) γ L S ∧
      ∀ᶠ m in atTop, Matches C (X.mesh m ω) (X.axis C ω) 15 γ L S m := by
  obtain ⟨k,hf⟩ : ∃ k, ∀ m ≥ k, Fine X C ω γ N m := eventually_atTop.mp (he.and hp)
  obtain ⟨B,D,hB,hD,hb⟩ := Fine.bounds hg hf
  let R := max (2*B/step k^γ) ((2*D+1000000*B)*2^γ)
  refine ⟨max (max B D) R,?_⟩
  intro L hL
  have h₁ := (max_le_iff.mp hL).1
  have h₂ := (max_le_iff.mp hL).2
  have hsN : Icc (0:ℝ) (S+1) ⊆ Icc 0 N := Icc_subset_Icc_right hN
  have hreg : ∀ s ∈ Icc (0:ℝ) N, ∀ t ∈ Icc (0:ℝ) N, s ≤ t →
      ∀ q : ℂ, ‖q-1‖ ≤ 10 → ‖X.axis C ω s q-X.axis C ω t q‖ ≤ L*(t-s)^γ := by
    intro s hs t ht hst q hq
    rcases hst.eq_or_lt with rfl|hlt
    · simp [Real.zero_rpow hg.ne']
    have hpos := sub_pos.mpr hlt
    obtain ⟨hx,hx'⟩ := hb _ hs q hq
    obtain ⟨hy,hy'⟩ := hb _ ht q hq
    rcases le_total (step k) (t-s) with ha|ha
    · have hw := (div_le_iff₀ (Real.rpow_pos_of_pos (step_pos k) γ)).mp
        ((max_le_iff.mp h₂).1)
      exact (norm_sub_le _ _).trans (by
        apply (show ‖X.axis C ω s q‖+‖X.axis C ω t q‖ ≤ 2*B by linarith).trans
        exact hw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (step_pos _).le ha hg.le) (hB.le.trans (max_le_iff.mp h₁).1)))
    obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one hpos (ha.trans (step_le k))
      (by norm_num : (0:ℝ)<1/2) (by norm_num)
    have hm₁ : step (m+1) < t-s := hm
    have hm₂ : t-s ≤ step m := hm'
    have hmk : k ≤ m := le_of_not_gt fun h =>
      not_lt_of_ge (ha.trans (step_anti h)) hm₁
    rw [step_succ] at hm₁
    have hu := (hf m hmk).spatial hs ht hq hm₂ hst (hx' _ hmk).1
    have hw : ‖X.axis C ω s q-X.axis C ω t q‖ ≤ (2*D+1000000*B)*step m^γ := by
      have ht₁ := (hx' _ hmk).2
      have ht₂ := (hy' _ hmk).2
      rw [norm_sub_rev] at ht₁ hu
      refine (norm_sub_le_norm_sub_add_norm_sub _ (X.product C m (index m s) ω q) _).trans
        ((add_le_add ht₁ (norm_sub_le_norm_sub_add_norm_sub _
          (X.product C m (index m t) ω q) _)).trans ?_)
      linarith only [hu,ht₂]
    refine hw.trans ?_
    calc
      _ ≤ (2*D+1000000*B) * (2*(t-s))^γ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (step_pos _).le (by linarith) hg.le) (by positivity)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hpos.le,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (max_le_iff.mp h₂).2 (by positivity)
  refine ⟨⟨fun s hs q hq => (hb s (hsN hs) q hq).1.trans (max_le_iff.mp h₁).1,?_⟩,?_⟩
  · intro s hs t ht q hq
    rcases le_total s t with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hreg _ (hsN hs) _ (hsN ht) h q hq
    rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hreg _ (hsN ht) _ (hsN hs) h q hq
  filter_upwards [eventually_ge_atTop k,
    (power_zero hg).eventually (gt_mem_nhds (show (0:ℝ) < 1/100 by norm_num))] with m hm hsmall
  intro i hi
  have hi' := node_le_iff.mp (hi.trans hN)
  obtain ⟨hr,heq⟩ := run_exact C (X.mesh m ω) (i := i)
    (fun j hj => ((hf m hm).1 j (lt_of_lt_of_le hj hi')).trans hsmall.le)
  refine ⟨hr,fun q hq => ?_⟩
  have hh := ((hb (node m i) ⟨node_nonneg _ _,hi.trans hN⟩ q hq).2 m hm).2
  rw [index_node] at hh
  rw [← heq]
  exact hh.trans (mul_le_mul_of_nonneg_right (max_le_iff.mp h₁).2
    (Real.rpow_nonneg (step_pos _).le _))

end Path
end Kpz.Profile.Sphere
