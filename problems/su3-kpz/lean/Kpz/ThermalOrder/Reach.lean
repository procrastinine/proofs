import Kpz.ThermalOrder.Pairs

/-!
# Total currents that are nearly time derivatives

For a charge in the range of the skew matrix, the total current with slowly varying weights is a time derivative up to an error that is small on the scale of its fluctuations.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d w w' m : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'}

/-- The current of `q` summed over the chain with weights is a time derivative, up to a small part of its fluctuations. The sum of the squares of the weights is at most `r^(p+1)`, and their gradients are
smaller by one power of the length `r`. The operator whose derivative is taken acts at distance at most `r` from the support of the weights. -/
def Smooth (η : Bond d) (β : ℝ) (ψ q : One d) : Prop :=
  ∀ (k p : ℕ) (ε A : ℝ), 0 < ε → 0 < A → ∀ᶠ r : ℕ in atTop, ∀ (n : ℕ) (F : ℤ → ℂ), n ≤ r^k → (∀ x, ‖F x‖ ≤ 1) → (∀ x, F x ≠ 0 → r ≤ x ∧ x+r ≤ n) → ∑ x ∈ box n, ‖F x‖^2 ≤ (r:ℝ)^(p+1) →
    (∀ s : Finset ℤ, ∑ x ∈ s, ‖F x-F (x-1)‖^2 ≤ A^2*r^p) → ∃ W : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, F x•placeAt (η.jcur2 q) n x) ≤ ε*√((r:ℝ)^(p+1)) ∧ deviation (fieldEnergy η β ψ n) 1 W ≤ ε*√((r:ℝ)^(p+2)) ∧
      Avoid (fun i => ∀ x, F x ≠ 0 → (r:ℝ) < |(i.val:ℝ)-x|) W ∧ ‖W‖ ≤ ε*(r:ℝ)^(k+1)

theorem jcur2_add (η : Bond d) (p q : One d) : η.jcur2 (p+q) = η.jcur2 p+η.jcur2 q := by
  simp only [Bond.jcur2,loc_add,Matrix.mul_add,Matrix.add_mul,← smul_add]
  congr 1
  abel

theorem jcur2_smul (η : Bond d) (z : ℂ) (q : One d) : η.jcur2 (z•q) = z•η.jcur2 q := by
  simp only [Bond.jcur2,loc_smul,Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  rw [smul_comm]

theorem placeAt_add (X Y : Obs d w) (n : ℕ) (x : ℤ) : placeAt (X+Y) n x = placeAt X n x+placeAt Y n x := by
  unfold placeAt
  split
  · exact map_add _ _ _
  · rw [add_zero]

theorem placeAt_smul (z : ℂ) (X : Obs d w) (n : ℕ) (x : ℤ) : placeAt (z•X) n x = z•placeAt X n x := by
  unfold placeAt
  split
  · exact map_smul _ _ _
  · rw [smul_zero]

theorem Smooth.zero (hψ : Admissible η ψ) : Smooth η β ψ 0 := by
  intro k p ε A hε _
  refine Eventually.of_forall fun r n F _ _ _ _ _ => ⟨0,?_,?_,Avoid.zero,?_⟩
  · have h : ∀ x : ℤ, placeAt (η.jcur2 (0 : One d)) n x = 0 := fun x => by
      have := jcur2_smul η 0 0
      rw [zero_smul,zero_smul] at this
      rw [this]
      have := placeAt_smul 0 (0 : Obs d 2) n x
      rwa [zero_smul,zero_smul] at this
    simp only [h,smul_zero,sum_const_zero,map_zero,sub_zero]
    rw [dev_zero (hψ.exponent β n)]
    positivity
  · rw [dev_zero (hψ.exponent β n)]
    positivity
  · rw [norm_zero]
    positivity

theorem Smooth.add (hψ : Admissible η ψ) {p q : One d} (hp : Smooth η β ψ p) (hq : Smooth η β ψ q) : Smooth η β ψ (p+q) := by
  intro k a ε A hε hA
  filter_upwards [hp k a (ε/2) A (by positivity) hA,hq k a (ε/2) A (by positivity) hA] with r h₁ h₂ n F hn hF hr hs hd
  obtain ⟨W,k₁,k₂,k₅,k₆⟩ := h₁ n F hn hF hr hs hd
  obtain ⟨V,k₃,k₄,k₇,k₈⟩ := h₂ n F hn hF hr hs hd
  have hH := hψ.exponent β n
  refine ⟨W+V,?_,?_,k₅.add k₇,(norm_add_le _ _).trans ((add_le_add k₆ k₈).trans_eq (by ring))⟩
  · have e : dot (η.HZ 0 (n+1)) (W+V)-∑ x ∈ box n, F x•placeAt (η.jcur2 (p+q)) n x = (dot (η.HZ 0 (n+1)) W-∑ x ∈ box n, F x•placeAt (η.jcur2 p) n x)+
        (dot (η.HZ 0 (n+1)) V-∑ x ∈ box n, F x•placeAt (η.jcur2 q) n x) := by
      simp only [jcur2_add,placeAt_add,smul_add,sum_add_distrib,map_add]
      abel
    rw [e]
    exact (deviation_sum _ _ _ _ hH).trans ((add_le_add k₁ k₃).trans_eq (by ring))
  · exact (deviation_sum _ _ _ _ hH).trans ((add_le_add k₂ k₄).trans_eq (by ring))

theorem Smooth.sum (hψ : Admissible η ψ) {J : Type*} (s : Finset J) (q : J → One d) (h : ∀ i ∈ s, Smooth η β ψ (q i)) : Smooth η β ψ (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Smooth.zero hψ
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact Smooth.add hψ (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The separation scale at the time `r`. -/
def spacing (r : ℕ) : ℕ := ⌈(Real.log r)^2⌉₊

theorem spacing_large : Tendsto spacing atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem spacing_small (k : ℕ) : Tendsto (fun r : ℕ => (spacing r:ℝ)^k/r) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℕ => 2^k*((Real.log r)^(2*k)/r)) atTop (𝓝 0) := by
    have := (Real.isLittleO_pow_log_id_atTop (n:=2*k)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop (α:=ℕ)
    simpa using this.const_mul (2^k)
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1:ℝ)] with r hr
  have hr' : (1:ℝ) ≤ Real.log r := hr
  have h₁ : (spacing r:ℝ) ≤ 2*(Real.log r)^2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg (Real.log r))
    have h₂ : (1:ℝ) ≤ (Real.log r)^2 := one_le_pow₀ hr'
    unfold spacing
    linarith
  calc _ ≤ (2*(Real.log r)^2)^k/r := by gcongr
    _ = _ := by rw [mul_pow,← pow_mul]; ring

theorem spacing_tail {κ : ℝ} (hκ : 0 < κ) (l k : ℕ) : Tendsto (fun r : ℕ => ((r:ℝ)^k+3)^3*Real.exp (-(κ*((spacing r:ℝ)/4-2*l)))) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℕ => 64*Real.exp (2*κ*l)*(r:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (64*Real.exp (2*κ*l))
  refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4*(3*k+1)/κ),eventually_ge_atTop 1] with r hr hr₁
  have hr' : 4*(3*k+1)/κ ≤ Real.log r := hr
  have hr₀ : (1:ℝ) ≤ r := by exact_mod_cast hr₁
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr₀
  have h₁ : (Real.log r)^2 ≤ spacing r := Nat.le_ceil _
  have h₂ : ((3*k+1:ℕ):ℝ)*Real.log r ≤ κ*((spacing r:ℝ)/4) := by
    have : 4*(3*(k:ℝ)+1) ≤ κ*Real.log r := by
      have := (div_le_iff₀ hκ).mp hr'
      linarith
    push_cast
    nlinarith
  have h₃ : Real.exp (-(κ*((spacing r:ℝ)/4-2*l))) ≤ Real.exp (2*κ*l)*((r:ℝ)^(3*k+1))⁻¹ := by
    have e : ((r:ℝ)^(3*k+1))⁻¹ = Real.exp (-(((3*k+1:ℕ):ℝ)*Real.log r)) := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by linarith)]
    rw [e,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h₄ : ((r:ℝ)^k+3)^3 ≤ 64*(r:ℝ)^(3*k) := by
    have : (r:ℝ)^k+3 ≤ 4*(r:ℝ)^k := by linarith [one_le_pow₀ hr₀ (n:=k)]
    calc _ ≤ (4*(r:ℝ)^k)^3 := by gcongr
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm k 3]; norm_num
  calc _ ≤ 64*(r:ℝ)^(3*k)*(Real.exp (2*κ*l)*((r:ℝ)^(3*k+1))⁻¹) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

theorem current_sum (η : Bond d) {J : Type*} (s : Finset J) (v : J → ℂ) (q : J → One d) (n : ℕ) (x : ℤ) :
    placeAt (η.jcur2 (∑ i ∈ s, v i•q i)) n x = ∑ i ∈ s, v i•placeAt (η.jcur2 (q i)) n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    have h₁ := jcur2_smul η 0 0
    rw [zero_smul,zero_smul] at h₁
    rw [h₁]
    have h₂ := placeAt_smul 0 (0 : Obs d 2) n x
    rwa [zero_smul,zero_smul] at h₂
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,jcur2_add,placeAt_add,jcur2_smul,placeAt_smul,ih]

/-- Every scale of an average is admissible at large lengths. -/
theorem scales {C κ : ℝ} (hR : ∀ n : ℕ, Rates (fieldEnergy η β ψ n) 1 C κ) (hκ : 0 < κ) (l m M k p : ℕ) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, m ≤ 5*spacing r^8 ∧ (8^M*spacing r^8:ℕ)^3 ≤ δ*√(r:ℝ) ∧ (spacing r:ℝ)⁻¹ ≤ δ ∧ l+4*(8^M*spacing r^8) ≤ r ∧
      8*l < spacing r ∧ 200*spacing r ≤ spacing r^8 ∧ ∀ (n : ℕ) (F : ℤ → ℂ), n ≤ r^k → (∀ x, ‖F x‖ ≤ 1) → (∀ x, F x ≠ 0 → r ≤ x ∧ x+r ≤ n) → ∑ x ∈ box n, ‖F x‖^2 ≤ (r:ℝ)^(p+1) →
        (∀ s : Finset ℤ, ∑ x ∈ s, ‖F x-F (x-1)‖^2 ≤ A^2*r^p) → tail κ l n (spacing r) ≤ δ ∧
          ∀ i < M, Window (fieldEnergy η β ψ n) 1 C κ l (spacing r) (8^i*spacing r^8) F (r^(p+1)) (A*√((r:ℝ)^p)) := by
  let u := min (δ^2/(8^M)^6) (1/(5*8^M))
  have hu : 0 < u := by positivity
  have hv : 0 < min δ 1 := by positivity
  filter_upwards [spacing_large.eventually_ge_atTop (8*l+m+⌈δ⁻¹⌉₊+3),(spacing_small 48).eventually_lt_const hu,(spacing_tail hκ l k).eventually_lt_const hv,eventually_ge_atTop 1] with r h₁ h₂ h₃ h₄
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h₄
  have hr₀ : (0:ℝ) < r := by linarith
  generalize spacing r = L at *
  have hL₁ : 1 ≤ L := by omega
  have hL : (1:ℝ) ≤ L := by exact_mod_cast hL₁
  have hL8 : L ≤ L^8 := Nat.le_self_pow (by norm_num) L
  have h₅ : (L:ℝ)^48 ≤ u*r := ((div_lt_iff₀ hr₀).mp h₂).le
  have hwide : 200*L ≤ L^8 := by
    have : 200 ≤ L^7 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ L by omega) 7)
    calc _ ≤ L^7*L := Nat.mul_le_mul_right L this
      _ = _ := by ring
  have hroom' : 5*(8^M*L^8) ≤ r := by
    have k₁ : (L:ℝ)^48 ≤ 1/(5*8^M)*r := h₅.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr₀.le)
    have k₂ : (L:ℝ)^8 ≤ (L:ℝ)^48 := pow_le_pow_right₀ hL (by norm_num)
    have k₃ : 5*(8^M*(L:ℝ)^8) ≤ r := by
      calc _ ≤ (5:ℝ)*(8^M*(1/(5*8^M)*r)) := by
            have := k₂.trans k₁
            gcongr
        _ = _ := by field_simp
    exact_mod_cast k₃
  have hl : l ≤ 8^M*L^8 := by
    have : 1*L^8 ≤ 8^M*L^8 := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
    omega
  refine ⟨by omega,?_,?_,by omega,by omega,hwide,fun n F hn hF hroom htot hslow => ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr₀.le]
    have : (L:ℝ)^48 ≤ δ^2/(8^M)^6*r := h₅.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr₀.le)
    calc _ = (8^M)^6*(L:ℝ)^48 := by push_cast; ring
      _ ≤ (8^M)^6*(δ^2/(8^M)^6*r) := by gcongr
      _ = _ := by field_simp
  · exact inv_le_of_inv_le₀ hδ ((Nat.le_ceil _).trans (by exact_mod_cast (show ⌈δ⁻¹⌉₊ ≤ L by omega)))
  · have ht : tail κ l n L ≤ min δ 1 := by
      refine le_trans ?_ h₃.le
      unfold tail
      have : (n:ℝ) ≤ (r:ℝ)^k := by exact_mod_cast hn
      gcongr
    refine ⟨ht.trans (min_le_left _ _),fun i hi => ?_⟩
    have hi' : 8^i*L^8 ≤ 8^M*L^8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi.le)
    have hbig : 200*L ≤ 8^i*L^8 := hwide.trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact ⟨hR n,by omega,hbig,ht.trans (min_le_right _ _),hF,fun x hx => by have := hroom x hx; push_cast; push_cast at hi' hroom'; constructor <;> [zify at hi' hroom'; zify at hi' hroom'] <;> omega,
      htot,by positivity,fun s => by rw [mul_pow,Real.sq_sqrt (by positivity)]; exact hslow s⟩

omit [NeZero d] in
theorem combine {n : ℕ} (Y : ι → Obs d n) (c : ι × ι → ℝ) (s : ι → ι → ℝ) (y B : ι → ℝ) (hB : ∀ a, 2*∑ e, s a e*B e = y a) :
    ∑ a, ((∑ e, c (a,e)*y e:ℝ):ℂ)•Y a = ∑ e, (B e:ℂ)•∑ p : ι × ι, (2*(c p:ℂ)*(s p.2 e:ℂ))•Y p.1 := by
  simp only [smul_sum,smul_smul]
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.ofReal_sum,sum_smul]
  refine sum_congr rfl fun f _ => ?_
  rw [← sum_smul]
  refine congrArg (·•Y a) ?_
  rw [← hB f]
  push_cast
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- A conserved sum of ordered pairs makes the current of every charge in the range of its matrix a time derivative on large scales. -/
theorem Conserved.smooth (hZ : Conserved η D c Z U m) (h : Charges η β ψ D) (G : GibbsLimit η β ψ) (y B : ι → ℝ) (hB : ∀ a, 2*∑ e, covariance₀ G (D a) (D e)*B e = y a) :
    Smooth η β ψ (∑ a, ((∑ e, c (a,e)*y e:ℝ):ℂ)•D a) := by
  obtain ⟨C,κ,K,hK,hu⟩ := h.uniform hZ G
  have hR (n : ℕ) := (hu n).1
  have hC := (hR 0).one_le
  have hκ := (hR 0).pos
  let b := scaleOf η D c Z U
  have hb : 1 ≤ b := (scaleOf_bounds η D c Z U).1
  have hb₀ : 0 < b := by linarith
  let N : ℝ := Fintype.card (ι × ι)
  let T := totalCost C b K (Fintype.card (ι × ι))
  let S := N*(72*C*((w+w'+3:ℕ)+1)^3*b^4)
  let Q := 432*C*(1+5*N)*b^4
  let V := 1+∑ e, |B e|
  have hT : 0 ≤ T := by
    simp only [T]
    unfold totalCost pairCost
    positivity
  have hS : 0 ≤ S := by positivity
  have hQ : 0 < Q := by positivity
  have hV : 1 ≤ V := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  intro k p ε A hε hA
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*S*V/ε)^2)
  have hM₀ : 0 < M := by
    have : (0:ℝ) < M := lt_of_le_of_lt (sq_nonneg _) hM
    exact_mod_cast this
  have hM' : (0:ℝ) < M := by exact_mod_cast hM₀
  let δ := min (min (ε/(2*(T+1)*(2+A)*V)) (ε/(Q*V))) (ε/(648*(1+N)*b^4*V))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hδ : 0 < δ := by positivity
  filter_upwards [scales hR hκ (w+w'+3) m M k p hA hδ,eventually_ge_atTop 1] with r hr hr₁ n F hn hF hroom htot hslow
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := hr
  obtain ⟨a₈,a₉⟩ := a₇ n F hn hF hroom htot hslow
  have hH := h.field.exponent β n
  have hr₂ : (1:ℝ) ≤ r := by exact_mod_cast hr₁
  have hr₀ : (0:ℝ) < r := by linarith
  have hL₀ : (0:ℝ) < spacing r := by exact_mod_cast (by omega : 0 < spacing r)
  have key (e : ι) := averaged (h.field.stationary β n).commute hM₀ a₉ (h.pairing hZ n) ((hu n).2 _ _ a₅ a₆) hb hK a₁ e
  choose W hW hW' hW'' hW₃ using key
  let q := √((r:ℝ)^(p+1))
  have hq₁ : 1 ≤ q := Real.one_le_sqrt.mpr (one_le_pow₀ hr₂)
  have hroots (i : ℕ) : √(r:ℝ)*√((r:ℝ)^i) = √((r:ℝ)^(i+1)) := by rw [← Real.sqrt_mul hr₀.le,pow_succ']
  have hsum (f : ι → Obs d (n+1)) {t : ℝ} (ht : 0 ≤ t) (hf : ∀ e, deviation (fieldEnergy η β ψ n) 1 (f e) ≤ t) : deviation (fieldEnergy η β ψ n) 1 (∑ e, (B e:ℂ)•f e) ≤ V*t := by
    refine (dev_sum hH _ _).trans ((sum_le_sum (g:=fun e => |B e| * t) fun e _ => ?_).trans ?_)
    · rw [dev_smul hH,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf e) (abs_nonneg _)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by simp only [V]; linarith) ht
  refine ⟨∑ e, (B e:ℂ)•W e,?_,?_,Avoid.sum _ _ fun e _ => ((hW'' e).smul _).mono fun i hi x hx => lt_of_le_of_lt (by exact_mod_cast a₄) (hi x hx),?_⟩
  · have he : dot (η.HZ 0 (n+1)) (∑ e, (B e:ℂ)•W e)-∑ x ∈ box n, F x•placeAt (η.jcur2 (∑ a, ((∑ e, c (a,e)*y e:ℝ):ℂ)•D a)) n x =
        ∑ e, (B e:ℂ)•(dot (η.HZ 0 (n+1)) (W e)-∑ p : ι × ι, (2*(c p:ℂ)*(covariance₀ G (D p.2) (D e):ℂ))•∑ x ∈ box n, F x•placeAt (η.jcur2 (D p.1)) n x) := by
      simp only [smul_sub,sum_sub_distrib,map_sum,map_smul]
      refine congrArg₂ (·-·) rfl ?_
      have e₁ : ∑ x ∈ box n, F x•placeAt (η.jcur2 (∑ a, ((∑ e, c (a,e)*y e:ℝ):ℂ)•D a)) n x = ∑ a, ((∑ e, c (a,e)*y e:ℝ):ℂ)•∑ x ∈ box n, F x•placeAt (η.jcur2 (D a)) n x := by
        simp only [current_sum,smul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => smul_comm _ _ _
      rw [e₁]
      exact combine _ c (fun a e => covariance₀ G (D a) (D e)) y B hB
    rw [he]
    have hroot : 2*S*V/ε ≤ √(M:ℝ) := (Real.le_sqrt (by positivity) hM'.le).mpr hM.le
    have hroot₀ : 0 < √(M:ℝ) := Real.sqrt_pos.mpr hM'
    have h₁ : S*√((r:ℝ)^(p+1)/M) ≤ ε/(2*V)*q := by
      rw [Real.sqrt_div (by positivity)]
      have : S/√(M:ℝ) ≤ ε/(2*V) := by
        rw [div_le_div_iff₀ hroot₀ (by positivity)]
        rw [div_le_iff₀ hε] at hroot
        linarith
      calc _ = S/√(M:ℝ)*q := by simp only [q]; ring
        _ ≤ _ := by gcongr
    have h₃ : (spacing r:ℝ)^3*√((r:ℝ)^(p+1)/(spacing r^8:ℕ)) ≤ δ*q := by
      have e₂ : √((r:ℝ)^(p+1)/(spacing r^8:ℕ)) = q/(spacing r:ℝ)^4 := by
        rw [Real.sqrt_div (by positivity),show ((spacing r^8:ℕ):ℝ) = ((spacing r:ℝ)^4)^2 by push_cast; ring,Real.sqrt_sq (by positivity)]
      rw [e₂]
      calc _ = (spacing r:ℝ)⁻¹*q := by field_simp
        _ ≤ _ := by gcongr
    have h₄ : (8^M*spacing r^8:ℕ)^3*(A*√((r:ℝ)^p)) ≤ δ*A*q := by
      calc _ ≤ δ*√(r:ℝ)*(A*√((r:ℝ)^p)) := by gcongr
        _ = _ := by simp only [q]; rw [← hroots p]; ring
    have h₅ : tail κ (w+w'+3) n (spacing r) ≤ δ*q := a₈.trans (le_mul_of_one_le_right hδ.le hq₁)
    have h₂ : T*((spacing r:ℝ)^3*√((r:ℝ)^(p+1)/(spacing r^8:ℕ))+tail κ (w+w'+3) n (spacing r)+(8^M*spacing r^8:ℕ)^3*(A*√((r:ℝ)^p))) ≤ ε/(2*V)*q := by
      calc _ ≤ T*(δ*(2+A)*q) := mul_le_mul_of_nonneg_left (by linarith) hT
        _ ≤ (T+1)*(ε/(2*(T+1)*(2+A)*V)*(2+A)*q) := by
          gcongr
          · linarith
          · exact (min_le_left _ _).trans (min_le_left _ _)
        _ = _ := by field_simp
    refine (hsum _ (t:=ε/V*q) (by positivity) fun e => (hW e).trans ((add_le_add h₂ h₁).trans_eq (by field_simp; ring))).trans_eq (by field_simp; rfl)
  · refine (hsum W (t:=ε/V*√((r:ℝ)^(p+2))) (by positivity) fun e => (hW' e).trans ?_).trans_eq (by field_simp)
    calc _ ≤ Q*(δ*√(r:ℝ)*√((r:ℝ)^(p+1))) := mul_le_mul_of_nonneg_left (by gcongr) hQ.le
      _ = Q*δ*√((r:ℝ)^(p+2)) := by rw [← hroots (p+1)]; ring
      _ ≤ Q*(ε/(Q*V))*√((r:ℝ)^(p+2)) := by gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
      _ = _ := by field_simp
  · let X : ℝ := ((8^M*spacing r^8:ℕ):ℝ)
    have hX₁ : 1 ≤ X := by
      have h₀ : 0 < spacing r := by omega
      have : 0 < 8^M*spacing r^8 := by positivity
      exact Nat.one_le_cast.mpr this
    have k₁ : (8*X+1)^2 ≤ 81*(δ*r) := by
      have e₁ : X^2 ≤ X^3 := pow_le_pow_right₀ hX₁ (by norm_num)
      have e₂ : √(r:ℝ) ≤ r := Real.sqrt_le_iff.mpr ⟨hr₀.le,by nlinarith⟩
      have e₃ : X^3 ≤ δ*r := le_trans a₂ (mul_le_mul_of_nonneg_left e₂ hδ.le)
      nlinarith
    have k₂ : (n:ℝ)+3 ≤ 4*(r:ℝ)^k := by
      have : (n:ℝ) ≤ (r:ℝ)^k := by exact_mod_cast hn
      linarith [one_le_pow₀ hr₂ (n:=k)]
    have k₃ (e : ι) : ‖W e‖ ≤ ε/V*(r:ℝ)^(k+1) := by
      calc _ ≤ _ := hW₃ e
        _ ≤ 4*(r:ℝ)^k*(2*(1+N)*(81*(ε/(648*(1+N)*b^4*V)*r))*b^4) := by
          gcongr
          exact k₁.trans (by gcongr; exact min_le_right _ _)
        _ = _ := by field_simp; ring
    refine (norm_sum_le_of_le (n:=fun e => |B e| * (ε/V*(r:ℝ)^(k+1))) _ fun e _ => ?_).trans ?_
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (k₃ e) (abs_nonneg _)
    · rw [← sum_mul]
      calc _ ≤ V*(ε/V*(r:ℝ)^(k+1)) := mul_le_mul_of_nonneg_right (by simp only [V]; linarith) (by positivity)
        _ = _ := by field_simp

end Kpz.ThermalOrder
