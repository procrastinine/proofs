import Kpz.ThermalCorrected.StripExcess

/-!
# The weight of a selected cut far from the end of a chain

An operator near the left end changes the weight of every configuration by
the same factor once the configuration has a cut behind the operator. The
weight of a selected cut therefore converges to a fixed multiple of the
total weight, and the error decays exponentially in the distance.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalState.Block Kpz.Experiment
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {d n m a o k N y : ℕ} [NeZero d]

section Scalar
variable (L : Law)

/-- A sum over lists of blocks, arranged by the last block. -/
theorem sum_last {E : Type*} [AddCommMonoid E] (f : List ℕ → E) (n : ℕ) :
    ∑ js ∈ pieces (n+1), f js =
      ∑ j ∈ range (n+1), ∑ ks ∈ pieces (n-j), f (ks ++ [j]) := by
  have h (g : List ℕ → E) (n : ℕ) : ∑ js ∈ pieces n, g js = ∑ js ∈ pieces n, g js.reverse :=
    sum_nbij' List.reverse List.reverse (fun _ h => by simpa [mem_pieces,span_reverse] using h)
      (fun _ h => by simpa [mem_pieces,span_reverse] using h) (fun _ _ => List.reverse_reverse _)
      (fun _ _ => List.reverse_reverse _) fun _ _ => by rw [List.reverse_reverse]
  rw [h,sum_pieces]
  refine sum_congr rfl fun j _ => ?_
  rw [h]
  exact sum_congr rfl fun ks _ => by rw [List.reverse_cons,List.reverse_reverse]

/-- The solution of a renewal equation with a source. -/
theorem convolution {g f : ℕ → ℂ} (h₀ : g 0 = f 0)
    (h : ∀ k < N, g (k+1) = ∑ j ∈ range (k+1), (L.w j:ℂ) * g (k-j) + f (k+1)) (hk : k ≤ N) :
    g k = ∑ t ∈ range (k+1), f t * (L.u (k-t):ℂ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [h₀,L.start]
    | succ k =>
      rw [h k (by omega),sum_congr rfl fun j hj => congrArg (_ * ·)
        (ih (k-j) (by omega) (by omega)),sum_range_succ (n:=k+1),Nat.sub_self,L.start]
      simp only [Finset.mul_sum]
      rw [Complex.ofReal_one,mul_one]
      refine congrArg (· + _) ?_
      have hs : ∑ j ∈ range (k+1), ∑ t ∈ range (k-j+1), (L.w j:ℂ) * (f t * (L.u (k-j-t):ℂ)) =
          ∑ t ∈ range (k+1), ∑ j ∈ range (k-t+1), (L.w j:ℂ) * (f t * (L.u (k-j-t):ℂ)) :=
        sum_comm' fun j t => by simp only [mem_range]; omega
      rw [hs]
      refine sum_congr rfl fun t ht => ?_
      have ht' := mem_range.mp ht
      rw [show k+1-t = k-t+1 by omega,L.recurrence,Complex.ofReal_sum,Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [show k-j-t = k-t-j by omega,Complex.ofReal_mul]
      ring

lemma linear_decay {q : ℝ} (hq : 0 ≤ q) (h : q < 1) (k : ℕ) :
    ((k:ℝ)+1)*q^k ≤ (1-q)⁻¹ := by
  have hs : ((k:ℝ)+1)*q^k ≤ ∑ j ∈ range (k+1), q^j := by
    have := card_nsmul_le_sum (range (k+1)) (fun j => q^j) (q^k) fun j hj =>
      pow_le_pow_of_le_one hq h.le (Nat.lt_succ_iff.mp (mem_range.mp hj))
    rwa [card_range,nsmul_eq_mul,Nat.cast_succ] at this
  refine hs.trans ?_
  have hsum := summable_geometric_of_lt_one hq h
  rw [← tsum_geometric_of_lt_one hq h]
  exact hsum.sum_le_tsum _ fun _ _ => pow_nonneg hq _

/-- An exponentially small source leads to an exponentially fast limit. -/
theorem convolution_limit {f : ℕ → ℂ} {A q : ℝ} (hA : 0 ≤ A) (hq : 0 < q) (hq' : q < 1)
    (hρ : L.ρ ≤ q^2) (hf : ∀ t ≤ N, ‖f t‖ ≤ A*(q^2)^t) (hk : k ≤ N) :
    ‖∑ t ∈ range (k+1), f t * (L.u (k-t):ℂ) - (L.c:ℂ) * ∑ t ∈ range (N+1), f t‖ ≤
      A*((L.K+L.c)*(1-q)⁻¹)*q^k := by
  have hs : ∑ t ∈ range (N+1), f t = ∑ t ∈ range (k+1), f t + ∑ t ∈ Ico (k+1) (N+1), f t :=
    (sum_range_add_sum_Ico f (by omega)).symm
  have he : ∑ t ∈ range (k+1), f t * (L.u (k-t):ℂ) - (L.c:ℂ) * ∑ t ∈ range (N+1), f t =
      ∑ t ∈ range (k+1), f t * ((L.u (k-t) - L.c:ℝ):ℂ) -
        (L.c:ℂ) * ∑ t ∈ Ico (k+1) (N+1), f t := by
    rw [hs,mul_add,← sub_sub]
    refine congrArg (· - _) ?_
    rw [Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by push_cast; ring
  have hq₂ := inv_nonneg.mpr (sub_nonneg.mpr hq'.le)
  have h₁ : ‖∑ t ∈ range (k+1), f t * ((L.u (k-t) - L.c:ℝ):ℂ)‖ ≤ A*(L.K*(1-q)⁻¹)*q^k := by
    have ht : ∀ t ∈ range (k+1), ‖f t * ((L.u (k-t) - L.c:ℝ):ℂ)‖ ≤ A*L.K*(q^k*q^k) := by
      intro t ht
      have ht' := mem_range.mp ht
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_mul (hf t (by omega)) ((L.error _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ L.rate.le hρ _) L.bound)) (abs_nonneg _) (by positivity)).trans_eq ?_
      have hp : (q^2)^t * (q^2)^(k-t) = q^k*q^k := by
        rw [← pow_add,Nat.add_sub_cancel' (by omega),← pow_mul,← pow_add]
        congr 1
        omega
      rw [mul_mul_mul_comm,hp]
    refine (norm_sum_le_of_le _ ht).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    have hl := mul_le_mul_of_nonneg_left (linear_decay hq.le hq' k)
      (mul_nonneg (mul_nonneg hA L.bound) (pow_nonneg hq.le k))
    exact (Eq.trans_le (by ring) hl).trans_eq (by ring)
  have h₂ : ‖(L.c:ℂ) * ∑ t ∈ Ico (k+1) (N+1), f t‖ ≤ A*(L.c*(1-q)⁻¹)*q^k := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg L.cpos.le]
    have ht : ∀ t ∈ Ico (k+1) (N+1), ‖f t‖ ≤ A*q^k*q^t := by
      intro t ht
      have ht' := mem_Ico.mp ht
      refine (hf t (by omega)).trans ?_
      rw [← pow_mul,mul_comm 2 t,mul_two,pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq.le hq'.le (by omega)) (by positivity)) hA
    have hg : ∑ t ∈ Ico (k+1) (N+1), q^t ≤ (1-q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq.le hq']
      exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _
        fun _ _ => pow_nonneg hq.le _
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le_of_le _ ht).trans_eq
      (Finset.mul_sum ..).symm) L.cpos.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity))
      L.cpos.le).trans_eq (by ring)
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

lemma tail_mass (R : Cluster.Rates L m) (k l : ℕ) :
    ∑ j ∈ Ico k l, L.w j ≤ (R.cellMass+Real.exp (R.c*m))*Real.exp (-(R.c*k)) := by
  have hc := R.tilt.le
  have hz := R.cellMass_nonneg
  rw [add_mul]
  by_cases hk : m ≤ k
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hi : Set.InjOn (fun j => (([] : List (Fin m)),j-m)) (Ico k l : Set ℕ) := by
      intro x hx y hy he
      have h₁ := mem_Ico.mp (mem_coe.mp hx)
      have h₂ := mem_Ico.mp (mem_coe.mp hy)
      have h₃ := congrArg Prod.snd he
      dsimp only at h₃
      omega
    have h := R.long_mass (e:=k) ((Ico k l).image fun j => (([] : List (Fin m)),j-m))
      fun x hx => by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        have := mem_Ico.mp hj
        have hs : Cell.size (([] : List (Fin m)),j-m) = 0+(j-m+m+1) := Cell.size_eq _
        omega
    rw [sum_image hi] at h
    refine le_trans (sum_le_sum fun j hj => ?_) h
    have := mem_Ico.mp hj
    rw [Cell.prob,Cell.blocks]
    simp [Law.product,Nat.sub_add_cancel (by omega : m ≤ j)]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have h₁ : ∑ j ∈ Ico k l, L.w j ≤ 1 := by
      have h := L.survival_nonneg l
      rw [Law.survival] at h
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
        fun j _ _ => (L.wpos j).le) (sub_nonneg.mp h)
      exact mem_range.mpr (mem_Ico.mp hj).2
    refine h₁.trans ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have : (k:ℝ) ≤ m := by exact_mod_cast (not_le.mp hk).le
    nlinarith

end Scalar

section Rate
variable {L} (R : Cluster.Rates L m)

/-- Rate at which the weight of a cut converges. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.cutRate : ℝ :=
  Real.sqrt (max L.ρ (Real.exp (-R.c)))

/-- Price of an operator near the end in the weight of a cut. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.cutCost : ℝ :=
  (L.c+L.K)*(R.cellMass+Real.exp (R.c*m))*((L.K+L.c)*(1-R.cutRate)⁻¹)

lemma cutRate_pos : 0 < R.cutRate := Real.sqrt_pos.mpr (lt_max_of_lt_left L.rate)

lemma cutRate_lt : R.cutRate < 1 := by
  rw [Cluster.Rates.cutRate,Real.sqrt_lt' one_pos,one_pow]
  exact max_lt L.small (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_neg_of_pos R.tilt))

lemma cutRate_sq : R.cutRate^2 = max L.ρ (Real.exp (-R.c)) :=
  Real.sq_sqrt (L.rate.le.trans (le_max_left _ _))

lemma total_ge : 1 ≤ L.c+L.K := by have := L.upper 0; rwa [L.start] at this

lemma tilt_ge : 1 ≤ R.cellMass+Real.exp (R.c*m) :=
  (Real.one_le_exp (mul_nonneg R.tilt.le (Nat.cast_nonneg _))).trans
    (le_add_of_nonneg_left R.cellMass_nonneg)

lemma cutCost_ge : L.c+L.K ≤ R.cutCost := by
  have h₁ := total_ge (L:=L)
  have h₂ := tilt_ge R
  have h₃ : 1 ≤ (1-R.cutRate)⁻¹ :=
    (one_le_inv₀ (sub_pos.mpr (cutRate_lt R))).mpr (by linarith [cutRate_pos R])
  have h₄ : 1 ≤ (L.K+L.c)*(1-R.cutRate)⁻¹ := by
    rw [add_comm]
    exact one_le_mul_of_one_le_of_one_le h₁ h₃
  unfold Cluster.Rates.cutCost
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le h₂ h₄)

end Rate

section Density
variable (η : Bond d) (β : ℝ) (T : Scale (Z η β))

/-- Exposing the last block of a free interval. -/
theorem free_block (h : a+(k+1) ≤ n) :
    free η β T n a (k+1) = ∑ j ∈ range (k+1), (law η β T).w j •
      (free η β T n a (k-j) * run η β n (a+(k-j)) [j]) := by
  rw [free,sum_last]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [free,Finset.sum_mul,Finset.smul_sum]
  refine sum_congr rfl fun ks hk => ?_
  have hk' := (mem_pieces _ _).mp hk
  rw [product_append,run_append η β (by rw [span_append,span_eq,hk']; simp [span]; omega),hk',
    Law.product_cons,Law.product_nil,mul_one,Matrix.smul_mul,smul_smul,mul_comm]

/-- A selected cut lies behind a long block. -/
theorem selected_block (h : a+(k+1) ≤ n) :
    selected η β T m n a (k+1) = ∑ j ∈ Ico m (k+1), (law η β T).w j •
      (free η β T n a (k-j) * run η β n (a+(k-j)) [j]) := by
  classical
  have hc : selected η β T m n a (k+1) = ∑ js ∈ pieces (k+1),
      if Cell.marked m js then (law η β T).product js • run η β n a js else 0 := by
    rw [selected,Cell.cuts,sum_filter]
  rw [hc,sum_last,← sum_filter_of_ne (p:=fun j => m ≤ j)]
  · have hf : (range (k+1)).filter (fun j => m ≤ j) = Ico m (k+1) := by
      ext j
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [hf]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_Ico.mp hj
    rw [free,Finset.sum_mul,Finset.smul_sum]
    refine sum_congr rfl fun ks hk => ?_
    have hk' := (mem_pieces _ _).mp hk
    rw [ite_eq_left (by simp [Cell.marked]; omega),product_append,
      run_append η β (by rw [span_append,span_eq,hk']; simp [span]; omega),hk',
      Law.product_cons,Law.product_nil,mul_one,Matrix.smul_mul,smul_smul,mul_comm]
  · intro j _ hj
    by_contra hm
    exact hj (sum_eq_zero fun ks _ => ite_eq_right (by simp [Cell.marked]; omega))

end Density

section Limit
variable {η : Bond d} {β : ℝ} {T : Scale (Z η β)} {s : ℕ}
  {G : Kpz.ThermalTransport.Auxiliary.Joint (Kpz.Lax.SymIdx 2 s) d n}

open Kpz.ThermalTransport.Auxiliary SpinMoment

/-- Weight of a free interval with the end interaction inserted. -/
def endWeight (η : Bond d) (β : ℝ) (T : Scale (Z η β)) {s : ℕ}
    (G : Joint (SymIdx 2 s) d n) (k : ℕ) : ℂ := ntr (siteHom _ _ (free η β T n 0 k) * G)

lemma endWeight_bound (hk : k ≤ n) :
    ‖endWeight η β T G k‖ ≤ ((law η β T).c+(law η β T).K)*‖G‖ := by
  have h := (free_weighted (a:=0) (k:=k) (n:=n) η β T (by omega)).widen le_rfl
    (by omega : 0+k ≤ n)
  exact (h.joint G).trans (mul_le_mul_of_nonneg_right ((law η β T).upper _) (norm_nonneg _))

lemma block_drop (hG : Past o G) {j : ℕ} (ho : o ≤ y) (hj : y+(j+1) ≤ n) (P : Obs d n)
    (hP : Before y P) :
    ntr (siteHom _ _ (P * run η β n y [j]) * G) = ntr (siteHom _ _ P * G) := by
  have hr := run_weighted (js:=[j]) (a:=y) (n:=n) η β (by simpa [span] using hj)
  have hG' : Past y G := hG.mono fun _ h => ho.trans h
  have hP' : Past y (siteHom (SymIdx 2 s) (Cfg d n) P) := Misses.site hP
  have : Nonempty (SymIdx 2 s) := inferInstance
  rw [(commute_separate hP hr.left).eq,map_mul,Matrix.mul_assoc,
    split_past hr.left (hP'.mul hG'),hr.mass,Complex.ofReal_one,one_mul]

/-- One term in the expansion by the last block. -/
def lastWeight (η : Bond d) (β : ℝ) (T : Scale (Z η β)) {s : ℕ}
    (G : Joint (SymIdx 2 s) d n) (y j : ℕ) : ℂ :=
  ntr (siteHom _ _ (free η β T n 0 (y-j) * run η β n (0+(y-j)) [j]) * G)

lemma endWeight_next (hy : y+1 ≤ n) :
    endWeight η β T G (y+1) =
      ∑ j ∈ range (y+1), ((law η β T).w j:ℂ) * lastWeight η β T G y j := by
  rw [endWeight,free_block η β T (by omega),map_sum,Finset.sum_mul,ntr_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.coe_smul,map_smul,Matrix.smul_mul,ntr_smul]
  rfl

lemma cutWeight_next (hy : y+1 ≤ n) :
    cutWeight T m G (y+1) =
      ∑ j ∈ Ico m (y+1), ((law η β T).w j:ℂ) * lastWeight η β T G y j := by
  rw [cutWeight,selected_block η β T (by omega),map_sum,Finset.sum_mul,ntr_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.coe_smul,map_smul,Matrix.smul_mul,ntr_smul]
  rfl

lemma lastWeight_near (hG : Past o G) (hy : y+1 ≤ n) {j : ℕ} (hj : o+j ≤ y) :
    lastWeight η β T G y j = endWeight η β T G (y-j) := by
  have h := (free_weighted (a:=0) (k:=y-j) (n:=n) η β T (by omega)).right
  exact block_drop hG (by omega) (by omega) _ h

lemma lastWeight_bound (hy : y+1 ≤ n) {j : ℕ} (hj : j ≤ y) :
    ‖lastWeight η β T G y j‖ ≤ ((law η β T).c+(law η β T).K)*‖G‖ := by
  have h₁ := free_weighted (a:=0) (k:=y-j) (n:=n) η β T (by omega)
  have h₂ := run_weighted (js:=[j]) (a:=0+(y-j)) (n:=n) η β (by simp [span]; omega)
  have h := (h₁.mul h₂ (by omega) (Nat.le_add_right ..)).widen le_rfl
    (show _ ≤ n by simp [span]; omega)
  rw [mul_one] at h
  exact (h.joint G).trans (mul_le_mul_of_nonneg_right ((law η β T).upper _) (norm_nonneg _))

variable (R : Cluster.Rates (law η β T) m)
include R

/-- The weight of a free interval has a limit once the interval is longer
than the support of the end interaction. -/
theorem endWeight_limit (hG : Past o G) (ho : o ≤ n) :
    ∃ Φ : ℂ, ∀ k ≤ n-o, ‖endWeight η β T G (o+k) - ((law η β T).c:ℂ)*Φ‖ ≤
      R.cutCost*‖G‖*R.cutRate^k := by
  let L := law η β T
  let g : ℕ → ℂ := fun k => endWeight η β T G (o+k)
  let f : ℕ → ℂ := fun k => match k with
    | 0 => g 0
    | k+1 => g (k+1) - ∑ j ∈ range (k+1), (L.w j:ℂ)*g (k-j)
  have hg : ∀ k < n-o, g (k+1) = ∑ j ∈ range (k+1), (L.w j:ℂ)*g (k-j) + f (k+1) :=
    fun k _ => (add_sub_cancel _ _).symm
  have hA : 0 ≤ (L.c+L.K)*(R.cellMass+Real.exp (R.c*m))*‖G‖ := by
    have := R.cellMass_nonneg
    have := total_ge (L:=L)
    positivity
  have hf : ∀ t ≤ n-o, ‖f t‖ ≤ ((L.c+L.K)*(R.cellMass+Real.exp (R.c*m))*‖G‖)*(R.cutRate^2)^t := by
    intro t ht
    cases t with
    | zero =>
      rw [pow_zero,mul_one]
      refine (endWeight_bound (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact le_mul_of_one_le_right (by linarith [total_ge (L:=L)]) (tilt_ge R)
    | succ k =>
      have h₁ : f (k+1) = ∑ j ∈ Ico (k+1) (o+k+1), (L.w j:ℂ) * lastWeight η β T G (o+k) j := by
        change endWeight η β T G (o+k+1) - _ = _
        rw [endWeight_next (by omega),← sum_range_add_sum_Ico _ (show k+1 ≤ o+k+1 by omega)]
        have he : ∑ j ∈ range (k+1), (L.w j:ℂ)*lastWeight η β T G (o+k) j =
            ∑ j ∈ range (k+1), (L.w j:ℂ)*g (k-j) := sum_congr rfl fun j hj => by
          have hj' := mem_range.mp hj
          rw [lastWeight_near hG (by omega) (by omega),Nat.add_sub_assoc (by omega)]
        rw [← he]
        exact add_sub_cancel_left _ _
      rw [h₁]
      have h₀ : ∀ j ∈ Ico (k+1) (o+k+1), ‖(L.w j:ℂ) * lastWeight η β T G (o+k) j‖ ≤
          L.w j*((L.c+L.K)*‖G‖) := fun j hj => by
        have hj' := mem_Ico.mp hj
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (L.wpos j).le]
        exact mul_le_mul_of_nonneg_left (lastWeight_bound (by omega) (by omega)) (L.wpos j).le
      refine (norm_sum_le_of_le _ h₀).trans ?_
      · rw [← Finset.sum_mul]
        have h₂ := tail_mass L R (k+1) (o+k+1)
        have h₃ : Real.exp (-(R.c*(k+1:ℕ))) ≤ (R.cutRate^2)^(k+1) := by
          rw [show -(R.c*(k+1:ℕ)) = (k+1:ℕ)*(-R.c) by ring,Real.exp_nat_mul,cutRate_sq]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _
        have h₄ := total_ge (L:=L)
        have h₅ := R.cellMass_nonneg
        refine (mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left h₃
          (by positivity))) (by positivity)).trans_eq (by ring)
  refine ⟨∑ t ∈ range (n-o+1), f t,fun k hk => ?_⟩
  have h := convolution_limit L hA (cutRate_pos R) (cutRate_lt R)
    ((le_max_left _ _).trans_eq (cutRate_sq R).symm) hf hk
  rw [← convolution L (g:=g) (f:=f) rfl hg hk] at h
  refine h.trans_eq ?_
  unfold Cluster.Rates.cutCost
  ring

/-- Far from the end, a selected cut has a fixed share of the total weight. -/
theorem cutWeight_limit (hG : Past o G) (hy : o ≤ y) (hn : y ≤ n) :
    ‖cutWeight T m G y - ((law η β T).survival m:ℂ)*endWeight η β T G n‖ ≤
      3*(R.cutCost*‖G‖)*R.cutRate^(y-o-m) := by
  let L := law η β T
  have hc := cutCost_ge R
  have h₁ := total_ge (L:=L)
  have hv := L.survival_nonneg m
  have hv' : L.survival m ≤ 1 := by
    rw [Law.survival]
    exact sub_le_self _ (sum_nonneg fun j _ => (L.wpos j).le)
  have hB : 0 ≤ R.cutCost*‖G‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have hs : ‖(L.survival m:ℂ)‖ = L.survival m := by
    rw [Complex.norm_real,Real.norm_of_nonneg hv]
  by_cases hm : o+m < y
  · obtain ⟨k,rfl⟩ : ∃ k, y = o+k+1 := ⟨y-o-1,by omega⟩
    obtain ⟨Φ,hΦ⟩ := endWeight_limit R hG (by omega)
    have hq := (cutRate_pos R).le
    have hq' := (cutRate_lt R).le
    have he : cutWeight T m G (o+k+1) = endWeight η β T G (o+k+1) -
        ∑ j ∈ range m, (L.w j:ℂ)*endWeight η β T G (o+(k-j)) := by
      rw [cutWeight_next hn,endWeight_next hn,
        ← sum_range_add_sum_Ico _ (show m ≤ o+k+1 by omega),eq_sub_iff_add_eq,add_comm]
      refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
      have hj' := mem_range.mp hj
      rw [lastWeight_near hG (by omega) (by omega),Nat.add_sub_assoc (by omega)]
    have hd : cutWeight T m G (o+k+1) - (L.survival m:ℂ)*endWeight η β T G n =
        (endWeight η β T G (o+(k+1)) - (L.c:ℂ)*Φ) -
        (∑ j ∈ range m, (L.w j:ℂ)*(endWeight η β T G (o+(k-j)) - (L.c:ℂ)*Φ)) -
        (L.survival m:ℂ)*(endWeight η β T G (o+(n-o)) - (L.c:ℂ)*Φ) := by
      rw [he,Nat.add_sub_cancel' (by omega : o ≤ n)]
      simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul]
      rw [Law.survival,Nat.add_assoc]
      push_cast
      ring
    let p := R.cutRate^(o+k+1-o-m)
    have hp (i : ℕ) (hi : k+1-m ≤ i) : R.cutRate^i ≤ p :=
      pow_le_pow_of_le_one hq hq' (by omega)
    have t₁ := (hΦ (k+1) (by omega)).trans (mul_le_mul_of_nonneg_left (hp _ (by omega)) hB)
    have t₂ : ‖∑ j ∈ range m, (L.w j:ℂ)*(endWeight η β T G (o+(k-j)) - (L.c:ℂ)*Φ)‖ ≤
        R.cutCost*‖G‖*p := by
      have hj : ∀ j ∈ range m, ‖(L.w j:ℂ)*(endWeight η β T G (o+(k-j)) - (L.c:ℂ)*Φ)‖ ≤
          L.w j*(R.cutCost*‖G‖*p) := fun j hj => by
        have hj' := mem_range.mp hj
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (L.wpos j).le]
        exact mul_le_mul_of_nonneg_left ((hΦ (k-j) (by omega)).trans
          (mul_le_mul_of_nonneg_left (hp _ (by omega)) hB)) (L.wpos j).le
      refine (norm_sum_le_of_le _ hj).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_of_le_one_left (mul_nonneg hB (pow_nonneg hq _)) ?_
      rw [Law.survival] at hv
      linarith
    have t₃ : ‖(L.survival m:ℂ)*(endWeight η β T G (o+(n-o)) - (L.c:ℂ)*Φ)‖ ≤
        R.cutCost*‖G‖*p := by
      rw [norm_mul,hs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv').trans ((hΦ (n-o) le_rfl).trans
        (mul_le_mul_of_nonneg_left (hp _ (by omega)) hB))
    rw [hd]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add t₁ t₂)) t₃).trans_eq ?_)
    change _ = 3*(R.cutCost*‖G‖)*p
    ring
  · rw [show y-o-m = 0 by omega,pow_zero,mul_one]
    have hb : (L.c+L.K)*‖G‖ ≤ R.cutCost*‖G‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    refine (norm_sub_le _ _).trans ((add_le_add ((cutWeight_bound y hn).trans hb)
      (?_ : _ ≤ R.cutCost*‖G‖)).trans (by linarith))
    rw [norm_mul,hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv').trans ((endWeight_bound le_rfl).trans hb)

end Limit
end Kpz.ThermalTransport.FiniteRow.Renewal
