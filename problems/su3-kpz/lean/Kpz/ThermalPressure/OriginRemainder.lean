import Kpz.ThermalPressure.OriginJet

/-!
# The remainder of the Taylor expansion of a sweep

The Taylor polynomial of a sweep at zero rapidity approximates the sweep in operator norm with
an error that does not depend on the length of the chain. Only the gates within a bounded
distance of the support contribute to a given order, and the product of a fixed number of gates
has bounded derivatives. Every further site gains one more factor of the rapidity, so the
remaining sites contribute a convergent geometric series.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Yangian Kpz.Yangian.Range.Row Kpz.ThermalTransport.Auxiliary Fin.NatCast
open scoped ContDiff

namespace Kpz.ThermalPressure.Origin

/-! ### Taylor polynomials -/

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma iterated_smooth {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine contDiff_infty.mpr fun k => ?_
    have h := contDiff_infty.mp ih (k+1)
    rw [Nat.cast_add,Nat.cast_one] at h
    exact h.deriv'

/-- A linear map on a finite-dimensional space commutes with derivatives, for any choice of the
norms. -/
lemma iterated_map [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] F) {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (u : ℝ) : iteratedDeriv n (fun t => A (f t)) u = A (iteratedDeriv n f u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, iteratedDeriv_succ]
    have h := ((iterated_smooth hf n).differentiable (by simp) u).hasDerivAt
    exact (A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u h).deriv

lemma smooth_map [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] F) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun t => A (f t) := A.toContinuousLinearMap.contDiff.comp hf

/-- The Taylor polynomial of degree `K` at zero with the coefficients `a`. -/
def taylorSum (K : ℕ) (a : ℕ → E) (u : ℝ) : E :=
  ∑ k ∈ range (K+1), (u^k/(k.factorial:ℝ)) • a k

lemma taylorSum_deriv (K : ℕ) (a : ℕ → E) (u : ℝ) :
    HasDerivAt (taylorSum (K+1) a) (taylorSum K (fun k => a (k+1)) u) u := by
  have h (k : ℕ) : HasDerivAt (fun u : ℝ => (u^k/(k.factorial:ℝ)) • a k)
      (((k:ℝ)*u^(k-1)/(k.factorial:ℝ)) • a k) u :=
    ((hasDerivAt_pow k u).div_const _).smul_const _
  have hs := HasDerivAt.fun_sum (u := range (K+1+1)) fun k _ => h k
  refine hs.congr_deriv ?_
  rw [sum_range_succ',taylorSum]
  simp only [Nat.cast_zero,zero_mul,zero_div,zero_smul,add_zero]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [Nat.factorial_succ,Nat.add_sub_cancel]
  push_cast
  have : ((k:ℝ)+1) ≠ 0 := by positivity
  field_simp

lemma taylorSum_zero (K : ℕ) (a : ℕ → E) : taylorSum K a 0 = a 0 := by
  unfold taylorSum
  rw [sum_eq_single_of_mem 0 (by simp) fun k _ hk => by simp [hk]]
  simp

/-- The remainder of a Taylor polynomial, from a bound on the next derivative. -/
theorem taylor_remainder (K : ℕ) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ v : ℝ, |v| ≤ 1 → ‖iteratedDeriv (K+1) f v‖ ≤ B) {u : ℝ} (hu : |u| ≤ 1) :
    ‖f u - taylorSum K (fun k => iteratedDeriv k f 0) u‖ ≤ B * |u|^(K+1) := by
  induction K generalizing f u with
  | zero =>
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Metric.closedBall 0 1)
      (C := B) (fun x _ => hf.differentiable (by simp) x) (fun x hx => by
        have := hB x (by simpa using hx)
        rwa [zero_add,iteratedDeriv_one] at this) (convex_closedBall 0 1)
      (Metric.mem_closedBall_self zero_le_one) (show u ∈ _ by simpa using hu)
    simpa [taylorSum] using h
  | succ K ih =>
    have hf' : ContDiff ℝ ∞ (deriv f) := by
      simpa only [iteratedDeriv_one] using iterated_smooth hf 1
    let g := fun v => f v - taylorSum (K+1) (fun k => iteratedDeriv k f 0) v
    have hg (v : ℝ) : HasDerivAt g
        (deriv f v - taylorSum K (fun k => iteratedDeriv k (deriv f) 0) v) v := by
      have h₁ := (hf.differentiable (by simp) v).hasDerivAt
      have h₂ := taylorSum_deriv K (fun k => iteratedDeriv k f 0) v
      simp only [iteratedDeriv_succ'] at h₂
      exact h₁.sub h₂
    have hb (v : ℝ) (hv : |v| ≤ |u|) :
        ‖deriv f v - taylorSum K (fun k => iteratedDeriv k (deriv f) 0) v‖ ≤ B*|u|^(K+1) := by
      have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
      have h := ih hf' (fun w hw => by
        rw [← iteratedDeriv_succ']; exact hB w hw) (hv.trans hu)
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg v) hv _) hB₀)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (s := Metric.closedBall 0 |u|) (fun x _ => (hg x).hasDerivWithinAt)
      (fun x hx => hb x (by simpa using hx)) (convex_closedBall 0 |u|)
      (Metric.mem_closedBall_self (abs_nonneg u)) (show u ∈ _ by simp)
    have h₀ : g 0 = 0 := by
      simp only [g,taylorSum_zero,iteratedDeriv_zero,sub_self]
    rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs] at h
    calc
      _ ≤ B*|u|^(K+1)*|u| := h
      _ = _ := by ring

end Calculus

/-! ### Paths with bounded derivatives -/

/-- A smooth path whose derivatives through order `K` are at most `c A^k` on `[-1, 1]`. -/
structure JetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : ℕ) (f : ℝ → E)
    (c A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ k ≤ K, ∀ u : ℝ, |u| ≤ 1 → ‖iteratedDeriv k f u‖ ≤ c*A^k

namespace JetBound

section Space
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : ℕ} {f : ℝ → E} {c A : ℝ}

lemma nonneg (h : JetBound K f c A) : 0 ≤ c := by
  simpa using (norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) 0 (by simp))

lemma const {a : E} (ha : ‖a‖ ≤ c) : JetBound K (fun _ => a) c 0 := by
  refine ⟨contDiff_const,fun k _ u _ => ?_⟩
  rw [iteratedDeriv_const]
  split_ifs with h
  · subst h; simpa using ha
  · rw [norm_zero,zero_pow h,mul_zero]

lemma map [FiniteDimensional ℝ E] (h : JetBound K f c A) (T : E →ₗ[ℝ] F)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) : JetBound K (fun u => T (f u)) c A := by
  refine ⟨smooth_map T h.smooth,fun k hk u hu => ?_⟩
  rw [iterated_map T h.smooth]
  exact (hT _).trans (h.bound k hk u hu)

/-- Every smooth path has bounded derivatives. -/
lemma exists_bound (K : ℕ) (hf : ContDiff ℝ ∞ f) (h₀ : ∀ u : ℝ, |u| ≤ 1 → ‖f u‖ ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ JetBound K f 1 A := by
  have hb (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |u| ≤ 1 → ‖iteratedDeriv k f u‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℝ) 1).exists_bound_of_continuousOn
      (iterated_smooth hf k).continuous.continuousOn
    exact ⟨max B 0,le_max_right _ _,fun u hu => (hB u (by simpa using hu)).trans (le_max_left _ _)⟩
  choose B hB₀ hB using hb
  have hs : ∀ k ≤ K, B k ≤ 1 + ∑ j ∈ range (K+1), B j := fun k hk =>
    (single_le_sum (f := B) (fun j _ => hB₀ j) (mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hA : 1 ≤ 1 + ∑ j ∈ range (K+1), B j :=
    le_add_of_nonneg_right (sum_nonneg fun j _ => hB₀ j)
  refine ⟨1 + ∑ j ∈ range (K+1), B j,hA,hf,fun k hk u hu => ?_⟩
  rw [one_mul]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simpa using h₀ u hu
  · exact ((hB k u hu).trans (hs k hk)).trans (le_self_pow₀ hA h.ne')

/-- The Taylor polynomial of a path with bounded derivatives. -/
lemma taylor (h : JetBound (K+1) f c A) {u : ℝ} (hu : |u| ≤ 1) :
    ‖f u - taylorSum K (fun k => iteratedDeriv k f 0) u‖ ≤ c*A^(K+1) * |u|^(K+1) :=
  taylor_remainder K h.smooth (fun v hv => h.bound (K+1) le_rfl v hv) hu

end Space

lemma mul {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {K : ℕ} {f g : ℝ → E} {c A c' A' : ℝ}
    (h : JetBound K f c A) (h' : JetBound K g c' A') (hA : 0 ≤ A) (_hA' : 0 ≤ A') :
    JetBound K (fun u => f u * g u) (c*c') (A+A') := by
  have hc := h.nonneg
  have hc' := h'.nonneg
  refine ⟨h.smooth.mul h'.smooth,fun k hk u hu => ?_⟩
  rw [iteratedDeriv_fun_mul ((contDiff_infty.mp h.smooth k).contDiffAt)
    ((contDiff_infty.mp h'.smooth k).contDiffAt),add_pow,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h₁ := h.bound i (hik.trans hk) u hu
  have h₂ := h'.bound (k-i) ((Nat.sub_le _ _).trans hk) u hu
  rw [mul_assoc,← nsmul_eq_mul]
  calc
    _ ≤ (k.choose i : ℝ)*‖iteratedDeriv i f u * iteratedDeriv (k-i) g u‖ := norm_nsmul_le
    _ ≤ (k.choose i : ℝ)*((c*A^i)*(c'*A'^(k-i))) := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
    _ = _ := by ring

end JetBound

/-! ### Change of the norm on matrices -/

section Norms

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Periodic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A path of matrices which is smooth for the norm of the maximal row sum is smooth for the
operator norm. -/
lemma l2_smooth {f : ℝ → Mat ι} (hf : Smooth f) : ContDiff ℝ ∞ f :=
  @smooth_map (Mat ι) (Mat ι) Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace _ _ _
    LinearMap.id f hf

/-- Both norms give the same derivatives. -/
lemma l2_iterated {f : ℝ → Mat ι} (hf : Smooth f) (n : ℕ) (u : ℝ) :
    iteratedDeriv n f u = @iteratedDeriv ℝ _ (Mat ι) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace n f u :=
  @iterated_map (Mat ι) (Mat ι) Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace _ _ _
    LinearMap.id f hf n u

lemma l2_same {f g : ℝ → Mat ι} (hf : Smooth f) (hg : Smooth g) {n : ℕ} (h : Same n f g) {k : ℕ}
    (hk : k ≤ n) : iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  rw [l2_iterated hf,l2_iterated hg]
  exact h k hk

end Norms

/-! ### Sweeps -/

section Sweeps

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Periodic

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V) [NeZero d]

/-- The distance of the pair gate from the exchange. -/
def gateGap (u : ℝ) : ℝ := ‖(physicalGate Q u).R - (physicalGate Q 0).R‖

lemma gateGap_nonneg (u : ℝ) : 0 ≤ gateGap Q u := norm_nonneg _

lemma norm_reduced (Z : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ) : ‖reduced Z‖ ≤ ‖Z‖ :=
  (norm_siteHom_le _).trans (norm_ptrA _)

omit [NeZero d] in
lemma reduced_sub (Z W : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ) :
    reduced (Z - W) = reduced Z - reduced W := map_sub (reducedMap d r) Z W

lemma reduced_reduced (Z : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ) :
    reduced (reduced Z) = reduced Z := by
  unfold reduced
  rw [Gate.ptrA_siteHomG]

/-- The part of a sweep that still acts on the register. -/
def residue (j : ℕ) (u : ℝ) (Y : ChainOp d r) : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ :=
  pulled Q j u Y - reduced (pulled Q j u Y)

/-- After an idle site only a multiple of the distance from the exchange still acts on the
register. -/
lemma residue_gate (u : ℝ) {j : Fin r} {Z : Matrix (Fin d × Cfg d r) (Fin d × Cfg d r) ℂ}
    (hZ : Idle j Z) :
    ‖((physicalGate Q u).Rg j)ᴴ * Z * (physicalGate Q u).Rg j -
      reduced (((physicalGate Q u).Rg j)ᴴ * Z * (physicalGate Q u).Rg j)‖ ≤
        4*gateGap Q u*‖Z‖ := by
  obtain ⟨h₁,h₂⟩ := step (physicalGate Q u) (physicalGate Q 0) (exchange_regular Q) hZ
  obtain ⟨S,hS⟩ : ∃ S, S = ((physicalGate Q 0).Rg j)ᴴ * Z * (physicalGate Q 0).Rg j := ⟨_,rfl⟩
  obtain ⟨W,hW⟩ : ∃ W, W = ((physicalGate Q u).Rg j)ᴴ * Z * (physicalGate Q u).Rg j := ⟨_,rfl⟩
  rw [← hS] at h₁ h₂
  rw [← hW] at h₂ ⊢
  have e : W - reduced W = (W - S) - reduced (W - S) := by
    rw [reduced_sub,show reduced S = S from h₁.symm]
    abel
  rw [e]
  calc
    _ ≤ ‖W - S‖ + ‖reduced (W - S)‖ := norm_sub_le _ _
    _ ≤ ‖W - S‖ + ‖W - S‖ := by gcongr; exact norm_reduced _
    _ ≤ 2*gateGap Q u*‖Z‖ + 2*gateGap Q u*‖Z‖ := add_le_add h₂ h₂
    _ = _ := by ring

lemma norm_pulled (j : ℕ) (u : ℝ) (Y : ChainOp d r) : ‖pulled Q j u Y‖ ≤ ‖Y‖ :=
  (norm_conj_le (upper_unitary Q j u).1).trans (norm_siteHom_le Y)

/-- One further gate acts on the residue only. -/
lemma residue_split {j : ℕ} (hj : j < r) (u : ℝ) {Y : ChainOp d r}
    (hI : Idle (⟨j,hj⟩ : Fin r) (pulled Q (j+1) u Y)) :
    ((physicalGate Q u).Rg ⟨j,hj⟩)ᴴ * residue Q (j+1) u Y * (physicalGate Q u).Rg ⟨j,hj⟩ =
      pulled Q j u Y - reduced (pulled Q (j+1) u Y) := by
  have h₁ : Commute (reduced (pulled Q (j+1) u Y)) ((physicalGate Q u).Rg ⟨j,hj⟩) :=
    site_commute (idle_site fun A => idle_ptr hI A) _
  unfold residue
  rw [Matrix.mul_sub,Matrix.sub_mul,← pulled_succ Q hj,conj_of_commute h₁ (gate_adjoint Q _ u)]

lemma residue_idle {j : ℕ} (hj : j < r) (u : ℝ) {Y : ChainOp d r}
    (hI : Idle (⟨j,hj⟩ : Fin r) (pulled Q (j+1) u Y)) :
    Idle (⟨j,hj⟩ : Fin r) (residue Q (j+1) u Y) :=
  hI.sub (idle_site fun A => idle_ptr hI A)

/-- **The residue gains one factor of the rapidity at each idle site.** -/
theorem residue_bound {p : ℕ} {Y : ChainOp d r} (hp : p ≤ r)
    (hY : ∀ k : Fin r, k.val < p → ∀ A, Commute Y (loc k A)) (u : ℝ) :
    ∀ i : ℕ, i + 1 ≤ p → ‖residue Q (p-1-i) u Y‖ ≤ (4*gateGap Q u)^(i+1)*‖Y‖
  | 0, h => by
    have hj : p - 1 < r := by omega
    have hI : Idle (⟨p-1,hj⟩ : Fin r) (pulled Q (p-1+1) u Y) :=
      pulled_idle Q (hY _ (by show p - 1 < p; omega)) u (by show p-1 < p-1+1; omega) (by omega)
    have h₁ := residue_gate Q u hI
    rw [← pulled_succ Q hj] at h₁
    rw [Nat.sub_zero,zero_add,pow_one]
    refine h₁.trans (mul_le_mul_of_nonneg_left (norm_pulled Q _ u Y) ?_)
    have := gateGap_nonneg Q u
    positivity
  | i + 1, h => by
    have ih := residue_bound hp hY u i (by omega)
    obtain ⟨j,hj⟩ : ∃ j, j = p - 1 - (i+1) := ⟨_,rfl⟩
    rw [show p - 1 - i = j + 1 by omega] at ih
    rw [← hj]
    have hjr : j < r := by omega
    have hI : Idle (⟨j,hjr⟩ : Fin r) (pulled Q (j+1) u Y) :=
      pulled_idle Q (hY _ (by show j < p; omega)) u (by show j < j+1; omega) (by omega)
    have h₁ := residue_gate Q u (residue_idle Q hjr u hI)
    rw [residue_split Q hjr u hI,reduced_sub,reduced_reduced,sub_sub_sub_cancel_right] at h₁
    refine h₁.trans ?_
    have := gateGap_nonneg Q u
    calc
      _ ≤ 4*gateGap Q u*((4*gateGap Q u)^(i+1)*‖Y‖) := by gcongr
      _ = _ := by ring

/-- One further site changes the sweep by at most the residue. -/
lemma cut_step {j : ℕ} (hj : j < r) (u : ℝ) {Y : ChainOp d r}
    (hI : Idle (⟨j,hj⟩ : Fin r) (pulled Q (j+1) u Y)) :
    ‖cutSweep Q j u Y - cutSweep Q (j+1) u Y‖ ≤ ‖residue Q (j+1) u Y‖ := by
  have h := congrArg ptrA (residue_split Q hj u hI)
  have h₂ : ptrA (pulled Q j u Y - reduced (pulled Q (j+1) u Y)) =
      cutSweep Q j u Y - cutSweep Q (j+1) u Y := by
    have e := map_sub (ptrAL (α := Fin d) (β := Cfg d r)) (pulled Q j u Y)
      (reduced (pulled Q (j+1) u Y))
    refine e.trans ?_
    congr 1
    exact Gate.ptrA_siteHomG _
  rw [← h₂,← h]
  exact (norm_ptrA _).trans (norm_conj_le (gate_adjoint Q _ u))

/-- **The sites beyond the first `K + 1` idle ones contribute terms of order `K + 1`.** -/
theorem cut_remainder {p K : ℕ} {Y : ChainOp d r} (hp : p ≤ r)
    (hY : ∀ k : Fin r, k.val < p → ∀ A, Commute Y (loc k A)) {u : ℝ}
    (hu : 8*gateGap Q u ≤ 1) (hK : K + 1 ≤ p) :
    ‖(physicalGate Q u).TcU Y - cutSweep Q (p-1-K) u Y‖ ≤ 2*(4*gateGap Q u)^(K+1)*‖Y‖ := by
  obtain ⟨a,ha⟩ : ∃ a, a = 4*gateGap Q u := ⟨_,rfl⟩
  have ha₀ : 0 ≤ a := by have := gateGap_nonneg Q u; rw [ha]; positivity
  have ha₁ : 2*a ≤ 1 := by rw [ha]; linarith
  have h (i : ℕ) (hi : K + i + 1 ≤ p) :
      ‖cutSweep Q (p-1-(K+i)) u Y - cutSweep Q (p-1-K) u Y‖ ≤
        (2*a^(K+1) - 2*a^(K+i+1))*‖Y‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := residue_bound Q hp hY u (K+i) (by omega)
      rw [← ha] at h₂
      obtain ⟨j,hj⟩ : ∃ j, j = p - 1 - (K+(i+1)) := ⟨_,rfl⟩
      rw [show p - 1 - (K+i) = j + 1 by omega] at h₁ h₂
      rw [← hj]
      have hjr : j < r := by omega
      have h₃ := cut_step Q hjr u (Y := Y)
        (pulled_idle Q (hY _ (by show j < p; omega)) u (by show j < j+1; omega) (by omega))
      have h₄ : 2*a^(K+(i+1)+1) ≤ a^(K+i+1) := by
        rw [show K+(i+1)+1 = K+i+1+1 by ring,pow_succ]
        nlinarith [pow_nonneg ha₀ (K+i+1)]
      calc
        _ = ‖(cutSweep Q j u Y - cutSweep Q (j+1) u Y) +
            (cutSweep Q (j+1) u Y - cutSweep Q (p-1-K) u Y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ a^(K+i+1)*‖Y‖ + (2*a^(K+1) - 2*a^(K+i+1))*‖Y‖ :=
          (norm_add_le _ _).trans (add_le_add (h₃.trans h₂) h₁)
        _ ≤ (2*a^(K+1) - 2*a^(K+(i+1)+1))*‖Y‖ := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          linarith
  have h₁ := h (p-1-K) (by omega)
  rw [show p-1-(K+(p-1-K)) = 0 by omega,← ha] at *
  have h₂ : cutSweep Q 0 u Y = (physicalGate Q u).TcU Y := pulled_zero Q u Y
  rw [h₂] at h₁
  refine h₁.trans ?_
  have := pow_nonneg ha₀ (K+(p-1-K)+1)
  gcongr
  linarith

/-- The derivatives of the pair gate are bounded near zero rapidity. -/
lemma gate_jet (K : ℕ) : ∃ A : ℝ, 1 ≤ A ∧ JetBound K (fun u => (physicalGate Q u).R) 1 A :=
  JetBound.exists_bound K (l2_smooth Q.smooth_R) fun u _ =>
    (norm_unitary (physicalGate Q u).unit_left).le

lemma gateAt_jet {K : ℕ} {A : ℝ} (h : JetBound K (fun u => (physicalGate Q u).R) 1 A) (k : Fin r) :
    JetBound K (fun u => (physicalGate Q u).Rg k) 1 A :=
  h.map ((thA k).toLinearMap.restrictScalars ℝ) fun X => norm_thA_le k X

lemma JetBound.star {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {f : ℝ → Matrix ι ι ℂ}
    {c A : ℝ} (h : JetBound K f c A) : JetBound K (fun u => (f u)ᴴ) c A :=
  h.map (adjointMap ι) fun X => (Matrix.l2_opNorm_conjTranspose X).le

/-- **The derivatives of a truncated sweep are bounded in terms of the number of its gates.** -/
lemma pulled_jet {K : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : JetBound K (fun u => (physicalGate Q u).R) 1 A) {q : ℕ} (hq : q ≤ r) {Y : ChainOp d r}
    (hY : ∀ k : Fin r, q ≤ k.val → ∀ A, Commute Y (loc k A)) {j : ℕ} (hj : j ≤ q) :
    JetBound K (fun u => pulled Q j u Y) ‖Y‖ (2*A*((q-j:ℕ):ℝ)) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,Nat.cast_zero,mul_zero]
    rw [show (fun u => pulled Q q u Y) = fun _ => siteHom (Fin d) (Cfg d r) Y from
      funext fun u => pulled_start Q hY u hq le_rfl]
    exact JetBound.const (norm_siteHom_le Y)
  | of_succ j hj ih =>
    have hjr : j < r := by omega
    have hg := gateAt_jet Q h (⟨j,hjr⟩ : Fin r)
    have h₁ := (hg.star.mul ih hA (by positivity)).mul hg (by positivity) hA
    rw [show (fun u => pulled Q j u Y) = _ from funext fun u => pulled_succ Q hjr u Y]
    have e₁ : (1*‖Y‖*1 : ℝ) = ‖Y‖ := by ring
    have e₂ : A + 2*A*((q-(j+1):ℕ):ℝ) + A = 2*A*((q-j:ℕ):ℝ) := by
      rw [show q - j = (q-(j+1))+1 by omega]
      push_cast
      ring
    rwa [e₁,e₂] at h₁

lemma cut_jet {K : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : JetBound K (fun u => (physicalGate Q u).R) 1 A) {q : ℕ} (hq : q ≤ r) {Y : ChainOp d r}
    (hY : ∀ k : Fin r, q ≤ k.val → ∀ A, Commute Y (loc k A)) {j : ℕ} (hj : j ≤ q) :
    JetBound K (fun u => cutSweep Q j u Y) ‖Y‖ (2*A*((q-j:ℕ):ℝ)) :=
  (pulled_jet Q hA h hq hY hj).map (ptrAL.restrictScalars ℝ) fun X => norm_ptrA X

lemma gap_bound {K : ℕ} {A : ℝ} (h : JetBound (K+1) (fun u => (physicalGate Q u).R) 1 A) {u : ℝ}
    (hu : |u| ≤ 1) : gateGap Q u ≤ A*|u| := by
  have h₀ : JetBound (0+1) (fun u => (physicalGate Q u).R) 1 A :=
    ⟨h.smooth,fun k hk => h.bound k (by omega)⟩
  have h₁ := h₀.taylor hu
  have e : taylorSum 0 (fun k => iteratedDeriv k (fun u => (physicalGate Q u).R) 0) u =
      (physicalGate Q 0).R := by simp [taylorSum]
  rw [e,zero_add,pow_one,pow_one,one_mul] at h₁
  exact h₁

lemma sweepJet_eq (k : ℕ) (Y : ChainOp d r) :
    sweepJet Q r k Y = iteratedDeriv k (fun u => (physicalGate Q u).TcU Y) 0 :=
  (l2_iterated (smooth_fixed Q Y) k 0).symm

lemma cut_coeff {p K k : ℕ} {Y : ChainOp d r} (hp : p ≤ r)
    (hY : ∀ k : Fin r, k.val < p → ∀ A, Commute Y (loc k A)) (hK : K + 1 ≤ p) (hk : k ≤ K) :
    iteratedDeriv k (fun u => cutSweep Q (p-1-K) u Y) 0 = sweepJet Q r k Y := by
  rw [sweepJet_eq]
  exact (l2_same (smooth_fixed Q Y) (smooth_cut Q _ Y)
    (sweep_truncated Q hp hY hK) hk).symm

/-- **The Taylor polynomial of a sweep**, with an error in operator norm which depends on the
length of the support and the degree but not on the length of the chain. -/
theorem sweep_remainder (K w : ℕ) : ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ {r p q : ℕ} {Y : ChainOp d r}, p ≤ r → q ≤ r → K + 1 ≤ p → p-1-K ≤ q → q ≤ p-1-K+w →
      (∀ k : Fin r, k.val < p ∨ q ≤ k.val → ∀ A, Commute Y (loc k A)) →
      ∀ u : ℝ, |u| ≤ u₀ →
        ‖(physicalGate Q u).TcU Y - taylorSum K (fun k => sweepJet Q r k Y) u‖ ≤
          C*‖Y‖*|u|^(K+1) := by
  obtain ⟨A,hA,hR⟩ := gate_jet Q (K+1)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨2*(4*A)^(K+1)+(2*A*w)^(K+1),1/(8*A),by positivity,by positivity,?_,?_⟩
  · rw [div_le_one (by positivity)]; linarith
  intro r p q Y hp hq hK hj hw hY u hu
  have hu₁ : |u| ≤ 1 := hu.trans (by rw [div_le_one (by positivity)]; linarith)
  have hg := gap_bound Q hR hu₁
  have hg₀ := gateGap_nonneg Q u
  have hg₁ : 8*gateGap Q u ≤ 1 := by
    have h₁ : A*|u| ≤ A*(1/(8*A)) := by gcongr
    have h₂ : A*(1/(8*A)) = 1/8 := by field_simp
    linarith
  have h₁ := cut_remainder Q hp (fun k hk => hY k (Or.inl hk)) hg₁ hK
  have hc := cut_jet Q hA₀.le hR hq (fun k hk => hY k (Or.inr hk)) hj
  have h₂ := hc.taylor hu₁
  have e : taylorSum K (fun k => iteratedDeriv k (fun u => cutSweep Q (p-1-K) u Y) 0) u =
      taylorSum K (fun k => sweepJet Q r k Y) u := by
    refine sum_congr rfl fun k hk => congrArg _ ?_
    exact cut_coeff Q hp (fun k hk => hY k (Or.inl hk)) hK
      (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [e] at h₂
  have h₃ : ((q-(p-1-K) : ℕ):ℝ) ≤ w := by exact_mod_cast (show q-(p-1-K) ≤ w by omega)
  calc
    _ ≤ ‖(physicalGate Q u).TcU Y - cutSweep Q (p-1-K) u Y‖ +
        ‖cutSweep Q (p-1-K) u Y - taylorSum K (fun k => sweepJet Q r k Y) u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*(4*gateGap Q u)^(K+1)*‖Y‖ +
        ‖Y‖*(2*A*((q-(p-1-K):ℕ):ℝ))^(K+1)*|u|^(K+1) := add_le_add h₁ h₂
    _ ≤ 2*(4*(A*|u|))^(K+1)*‖Y‖ + ‖Y‖*(2*A*w)^(K+1)*|u|^(K+1) := by gcongr
    _ = _ := by rw [← mul_assoc 4 A,mul_pow (4*A)]; ring

end Sweeps

end Kpz.ThermalPressure.Origin
