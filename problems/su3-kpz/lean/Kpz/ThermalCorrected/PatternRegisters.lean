import Kpz.ThermalCorrected.ListSystem
import Kpz.ThermalCorrected.PatternEnds
import Kpz.YangianCorrected.AtlasRename

/-!
# Registers of a translation-invariant correction

Suppose that a translation-invariant correction of the spin current passes the finite test. The rows of a large register with this correction then satisfy the
assumptions on single registers in the construction of the cut systems. On a fixed window they follow the rotation of the register, and
their joins and end terms have the size of the inverse of the register.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open StringAtlas Kpz.ThermalTransport.FiniteRow
attribute [local instance 100] LieRing.ofAssociativeRing

section Level
variable {ω α : Type} [Fintype α] [DecidableEq α] {F : Cartesian.Family ω (Mat α)} {t : Finset ω} {r m n : ℕ}

/-- The spin and the corrected current of an interval satisfy the relations of the first level. -/
theorem _root_.Kpz.Yangian.Corrected.Cartesian.Family.Tested.level (h : F.Tested t r) (hm : m ≤ n) :
    Fundamental.Level (Corrected.total F.encoded.site m n) (F.encoded.parameter m n (F.active t m n) (fun _ => 1)) := by
  have hs := F.inside_active t m n
  have he : F.encoded.parameter m n (F.active t m n) (fun _ => 1) = -(F.encoded.vary (fun _ => (1:ℝ))).charge m n (F.active t m n) := by
    simp only [Chain.parameter,Chain.charge,Chain.vary,one_smul]
  have ht := (F.test_iff m n _ _).mp (h.all hm (filter_subset ..) hs fun _ => 1)
  rw [he]
  exact ⟨(F.encoded.vary fun _ => (1:ℝ)).spin_total hm,Fundamental.covariant_neg ((F.encoded.vary fun _ => (1:ℝ)).vector_charge hm hs),by
    rw [Fundamental.residual_neg]
    exact neg_eq_zero.mpr ht⟩

end Level

variable {d : ℕ} [NeZero d] {S : Cartesian (One d)} {γ : Type} [Fintype γ] [DecidableEq γ] (P : Pattern S γ)

/-- The total spin of a window. -/
def windowSpin (k : ℕ) : Triple (Obs d k) := Corrected.total (P.family k).encoded.site 0 k

/-- The corrected current of a window. -/
def windowLevel (k : ℕ) : Triple (Obs d k) := (P.family k).encoded.parameter 0 k ((P.family k).active (P.inside k) 0 k) fun _ => 1

theorem window_atlas {r : ℕ} (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) (k : ℕ) : Nonempty (StringAtlas (windowSpin P k) (windowLevel P k)) :=
  nonempty_stringAtlas ((h.tested hw k).level (Nat.zero_le k)) ((h.tested hw k).compact 0 k)

omit [NeZero d] [Fintype γ] [DecidableEq γ] in
theorem basis_split {A B C : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (f : C →ₗ[ℂ] A) (u : B →ₗ[ℂ] A) {B' : Type} [Ring B'] [Algebra ℂ B']
    (v : B' →ₗ[ℂ] A) {X : Cartesian C} {Y : Cartesian B} {Z : Cartesian B'} (h : ∀ i, f (X i) = u (Y i)+v (Z i)) (a : Axis) :
    f (Cartesian.basis X a) = u (Cartesian.basis Y a)+v (Cartesian.basis Z a) := by
  cases a <;> simp only [Cartesian.basis,map_add,map_sub,map_smul,h] <;> module

omit [Fintype γ] [DecidableEq γ] in
/-- The spin of a window of two parts. -/
theorem windowSpin_split (k l : ℕ) (a : Axis) : Spin.pairSpin (windowSpin P k) (windowSpin P l) a =
    (windowSpin P (k+l) a).submatrix (cfgSplit d (rfl : k+l = k+l)).symm (cfgSplit d (rfl : k+l = k+l)).symm := by
  let g := (cfgSplit d (rfl : k+l = k+l)).symm
  have h₁ (m : ℕ) : windowSpin P m = Cartesian.basis (SpinMoment.spinOn S m 0 m) := by
    rw [windowSpin,← Cartesian.Family.basis_Q]
    exact congrArg Cartesian.basis (Pattern.sum_spin S m 0 m)
  have h₂ (i : Fin 3) : (SpinMoment.spinOn S (k+l) 0 (k+l) i).submatrix g g = SpinMoment.spinOn S k 0 k i ⊗ₖ (1 : Obs d l)+(1 : Obs d k) ⊗ₖ SpinMoment.spinOn S l 0 l i := by
    have k₁ : SpinMoment.spinOn S (k+l) 0 k i = padL d 0 (k+l) 0 k (SpinMoment.spinOn S k 0 k i) := by
      have := SpinMoment.spinOn_shift (S:=S) (n:=k+l) (o:=0) (k:=k) (by omega) le_rfl (Nat.zero_le k) i
      rw [this,Nat.add_zero,Nat.zero_add]
    have k₂ : SpinMoment.spinOn S (k+l) k (k+l) i = padL d 0 (k+l) k l (SpinMoment.spinOn S l 0 l i) := by
      have := SpinMoment.spinOn_shift (S:=S) (n:=k+l) (o:=k) (k:=l) le_rfl le_rfl (Nat.zero_le l) i
      rw [this,Nat.add_zero]
    have k₃ (X : Mat (Cfg d k × Cfg d l)) : (X.submatrix (cfgSplit d (rfl : k+l = k+l)) (cfgSplit d (rfl : k+l = k+l))).submatrix g g = X := by
      ext x y
      simp [g]
    rw [SpinMoment.spinOn_split (Nat.zero_le k) (Nat.le_add_right k l),k₁,k₂,pad_cfg_left (rfl : k+l = k+l),pad_cfg_right (rfl : k+l = k+l)]
    exact (congrArg₂ (·+·) (k₃ (auxHom (Cfg d k) (Cfg d l) (SpinMoment.spinOn S k 0 k i))) (k₃ (siteHom (Cfg d k) (Cfg d l) (SpinMoment.spinOn S l 0 l i))) :)
  let f : Obs d (k+l) →ₗ[ℂ] Mat (Cfg d k × Cfg d l) := { toFun := fun X => X.submatrix g g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  rw [h₁,h₁,h₁]
  exact (basis_split f (auxHom (Cfg d k) (Cfg d l)).toLinearMap (siteHom (Cfg d k) (Cfg d l)).toLinearMap h₂ a).symm

variable {P}

/-- The rows of one large register on a window follow the rotation of the register. -/
theorem window_follows {r : ℕ} (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) {k L e p : ℕ} (W : StringAtlas (windowSpin P k) (windowLevel P k)) (hk : 0 < k) (hkL : k ≤ L)
    (hp : 1 ≤ p) (he : 0 < e) (hl : 2*p*r ≤ e) {b z : ℝ} (hz : 0 < z) (hzb : z ≤ b/2) (hz₁ : |z| ≤ 1/2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop,
      ∀ hR : Ready L (P.size L) b p s, W.Follows (Rotor.single (s/z) s) C (C/(s:ℝ)^p) (rowMatrix (h.steps hw hR hz₁ e k) 0 k : Joint (SymIdx 2 s) d k) := by
  let K := P.size L
  let D := budget L K
  let B := k*Cartesian.Family.cost L p K+2*Real.exp (4*D)*(Real.exp (4*D)^2+1)
  have hB : 0 ≤ B := by
    have := Cartesian.Family.cost_nonneg L p K
    positivity
  have ht := h.tested hw k
  obtain ⟨C,hC,hs⟩ := register_follows W (ht.solution (Nat.zero_le k) fun _ => 1) p hp hz hB
  refine ⟨C,hC,hs.mono fun s hs hR => hs z le_rfl ((le_abs_self z).trans hz₁) _ (norm_isometry (rowMatrix_unit 0 k).2) ?_⟩
  have hzb' : |z| ≤ b/2 := by rwa [abs_of_pos hz]
  have h₁ := (h.units hw hR k).approx ht (P.windows k L) hR he hl hz₁ hzb' (Nat.zero_le k) (by omega : k-0 ≤ L)
  have h₂ := ((h.units hw hR k).valid 0 k hk (by omega)).close z (by rw [Complex.norm_real,Real.norm_eq_abs]; exact hz₁)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((h.units hw hR k).realRows hz₁ 0 k : Joint (SymIdx 2 s) d k) _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [Nat.sub_zero,Kpz.Yangian.Corrected.Symmetric.error]
  simp only [B,D,K]
  ring

/-- The rate of a register is of the size of the inverse of the register. -/
theorem rate_size {z : ℝ} (hz : 0 < z) {s : ℕ} (hs : 1 ≤ s) : 1/(s:ℝ) ≤ (1/z+1)*(Rotor.length (s/z) s)⁻¹ ∧ (Rotor.length (s/z) s)⁻¹ ≤ z/s := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₀ : 0 < (s:ℝ)/z := by positivity
  have h₁ : (s:ℝ)/z ≤ Rotor.length (s/z) s := by
    rw [Rotor.length]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : Rotor.length (s/z) s ≤ s*(1/z+1) := by
    rw [Rotor.length]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have k₁ : (s:ℝ)*(1/z+1) = s/z+s := by ring
    rw [k₁]
    nlinarith
  have h₃ : 0 < Rotor.length (s/z) s := h₀.trans_le h₁
  constructor
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (by linarith) h₃,one_mul,mul_comm]
    exact h₂
  · refine (inv_anti₀ h₀ h₁).trans_eq ?_
    rw [inv_div]

variable (P)

/-- The constant for the joins and the end terms of the rows. -/
def registerCost (L p e : ℕ) : ℝ := Cartesian.Family.joinCost L p e (P.size L)+4*Cartesian.Family.variationCost L (P.size L)

variable {P}

omit [NeZero d] [DecidableEq γ] in
theorem registerCost_parts (L p e : ℕ) : 0 ≤ registerCost P L p e ∧ Cartesian.Family.joinCost L p e (P.size L) ≤ registerCost P L p e ∧
    4*Cartesian.Family.variationCost L (P.size L) ≤ registerCost P L p e := by
  have h₁ := Cartesian.Family.joinCost_nonneg L p e (P.size L)
  have h₂ := Cartesian.Family.variationCost_nonneg L (P.size L)
  exact ⟨by unfold registerCost; positivity,by unfold registerCost; linarith,by unfold registerCost; linarith⟩

section Rows
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) {r : ℕ} (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) {L e p : ℕ} {b u : ℝ}
  (hR : ∀ i, Ready L (P.size L) b p (R.size i))

/-- The rows of the registers for a correction that passes the finite test. -/
def patternRows (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : ∀ i, 4 ≤ R.size i) (hp : 0 < p) (he : 0 < e) (hl : 2*p*r ≤ e) (hL : 2*e+1 ≤ L) :
    RegisterRows R d e (registerCost P L p e) where
  steps i n := h.steps hw (hR i) hu e n
  near i n := by
    have k₁ := h.strip hw (hR i) e hu ha (hs i) hp he hl hL n
    refine ⟨⟨k₁.memory,fun l k hk j hj => k₁.support l k hk j ?_⟩,fun k hk hk' => ?_⟩
    · rw [mem_between] at hj
      omega
    · have k₂ := k₁.near k hk hk'
      rw [CellWord.inverse_edge] at k₂
      exact k₂.trans (div_le_div_of_nonneg_right (registerCost_parts L p e).2.1 (Nat.cast_nonneg _))
  shift i {n k o x y} ho hx hy := (h.compatible hw (hR i) hu e).row_shift ho hx hy
  positive := (registerCost_parts L p e).1

end Rows

section Frames

/-- The atlas of a window of two parts. -/
def pairAtlas {k l : ℕ} (W : StringAtlas (windowSpin P (k+l)) (windowLevel P (k+l))) :
    StringAtlas (Spin.pairSpin (windowSpin P k) (windowSpin P l)) (fun a => (windowLevel P (k+l) a).submatrix (cfgSplit d (rfl : k+l = k+l)).symm (cfgSplit d (rfl : k+l = k+l)).symm) :=
  W.rename (cfgSplit d (rfl : k+l = k+l)).symm (windowSpin_split P k l)

/-- All sufficiently large registers satisfy the bounds on the three windows of a cut with the same constant. -/
theorem single_frames {r : ℕ} (h : P.Passes r) (hw : ∀ c, P.width c ≤ r) {k l L e a : ℕ} (W₁ : StringAtlas (windowSpin P k) (windowLevel P k))
    (W₂ : StringAtlas (windowSpin P l) (windowLevel P l)) (W₀ : StringAtlas (windowSpin P (k+l)) (windowLevel P (k+l))) (hk : 0 < k) (hl : 0 < l) (hkL : k+l ≤ L)
    (he : 0 < e) (hr : 2*(a+1)*r ≤ e) (hL : 2*e+1 ≤ L) {b z : ℝ} (hz : 0 < z) (hzb : |z| ≤ b/2) (hz₁ : |z| ≤ 1/2) : ∃ C : ℝ, 0 ≤ C ∧ ∃ s₀ : ℕ, ∀ {Ω ι : Type} [Fintype Ω]
      [DecidableEq Ω] [Nonempty Ω] (R : Registers Ω ι) (hR : ∀ i, Ready L (P.size L) b (a+1) (R.size i)) (hs : ∀ i, 4 ≤ R.size i), (∀ i, s₀ ≤ R.size i) → ∀ T : List ι,
        SingleFrames W₁ W₂ (pairAtlas W₀) (patternRows R h hw hR hz₁ hzb hs (Nat.succ_pos a) he hr hL) z T a C := by
  have hzb' : z ≤ b/2 := (le_abs_self z).trans hzb
  obtain ⟨C₁,h₁,k₁⟩ := window_follows h hw W₁ hk (by omega : k ≤ L) (Nat.succ_pos a) he hr hz hzb' hz₁
  obtain ⟨C₂,h₂,k₂⟩ := window_follows h hw W₂ hl (by omega : l ≤ L) (Nat.succ_pos a) he hr hz hzb' hz₁
  obtain ⟨C₃,h₃,k₃⟩ := window_follows h hw W₀ (by omega : 0 < k+l) hkL (Nat.succ_pos a) he hr hz hzb' hz₁
  obtain ⟨s₁,q₁⟩ := eventually_atTop.mp k₁
  obtain ⟨s₂,q₂⟩ := eventually_atTop.mp k₂
  obtain ⟨s₃,q₃⟩ := eventually_atTop.mp k₃
  let y := 1/z+1
  have hy : 1 ≤ y := le_add_of_nonneg_left (by positivity)
  have hy' : 1 ≤ y^(a+1) := one_le_pow₀ hy
  let c := registerCost P L (a+1) e
  have hc : 0 ≤ c := (registerCost_parts L (a+1) e).1
  let C := (C₁+C₂+C₃)*y^(a+1)+2*c*y
  have hC (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ C₁+C₂+C₃) : D ≤ C ∧ D*y^(a+1) ≤ C := by
    have l₁ : D*y^(a+1) ≤ (C₁+C₂+C₃)*y^(a+1) := by gcongr
    have l₂ : D ≤ D*y^(a+1) := le_mul_of_one_le_right hD hy'
    have l₃ : 0 ≤ 2*c*y := by positivity
    simp only [C]
    exact ⟨by linarith,by linarith⟩
  have hC₀ : 0 ≤ C := by positivity
  refine ⟨C,hC₀,max s₁ (max s₂ s₃),fun {Ω ι} _ _ _ R hR hs hs₀ T => ?_⟩
  have hrate (i : ι) : 0 ≤ R.rate z i := (R.rate_pos z i).le
  have hsize (i : ι) : 1/(R.size i : ℝ) ≤ y*R.rate z i := (rate_size hz (by have := hs i; omega : 1 ≤ R.size i)).1
  have hpow (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ C₁+C₂+C₃) (i : ι) : D/(R.size i : ℝ)^(a+1) ≤ C*R.rate z i^(a+1) := by
    have l₁ : D/(R.size i : ℝ)^(a+1) = D*(1/(R.size i : ℝ))^(a+1) := by rw [one_div,inv_pow,div_eq_mul_inv]
    rw [l₁]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hsize i) _) hD).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC D hD hD').2 (pow_nonneg (hrate i) _)
  have hpos (i : ι) : 0 ≤ C*R.rate z i^(a+1) := mul_nonneg hC₀ (pow_nonneg (hrate i) _)
  have hsm (i : ι) := hs₀ i
  refine ⟨fun i _ => ?_,fun i _ => ?_,fun i _ => ?_,fun i _ => ?_⟩
  · exact (q₁ (R.size i) (le_trans (le_max_left _ _) (hs₀ i)) (hR i)).mono (hC C₁ h₁ (by linarith)).1 (hpow C₁ h₁ (by linarith) i) (hrate i) (hpos i)
  · exact (q₂ (R.size i) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hs₀ i)) (hR i)).mono (hC C₂ h₂ (by linarith)).1 (hpow C₂ h₂ (by linarith) i)
      (hrate i) (hpos i)
  · exact ((q₃ (R.size i) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hs₀ i)) (hR i)).rename _ (windowSpin_split P k l)).mono
      (hC C₃ h₃ (by linarith)).1 (hpow C₃ h₃ (by linarith) i) (hrate i) (hpos i)
  · have l₁ : 2*(registerCost P L (a+1) e/R.size i) = 2*c*(1/(R.size i : ℝ)) := by rw [mul_one_div,mul_div_assoc]
    rw [l₁]
    refine (mul_le_mul_of_nonneg_left (hsize i) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hrate i)
    exact le_add_of_nonneg_left (by positivity)

end Frames

section Ends
variable (P₀ : Pattern S γ) (κ : ℝ) {η : Bond d} {m : ℕ}

/-- The constant for the errors of the train identity. -/
def trainPrice (η : Bond d) (f : Completion S) (L p e : ℕ) : ℝ :=
  (1+(2*(e:ℝ)+1)*(2*((2*(e:ℝ)+1)*‖η.h‖)+(4*Cartesian.Family.variationCost L ((P₀.tagged κ).size L)+2*f.size)))*windowPrice η f L p ((P₀.tagged κ).size L)

variable {P₀ κ} {f : Completion S}

theorem trainPrice_le (η : Bond d) (f : Completion S) (L p e : ℕ) : windowPrice η f L p ((P₀.tagged κ).size L) ≤ trainPrice P₀ κ η f L p e := by
  have h₁ := Cartesian.Family.variationCost_nonneg L ((P₀.tagged κ).size L)
  have h₂ := f.size_nonneg
  have h₃ := norm_nonneg η.h
  exact le_mul_of_one_le_left (windowPrice_nonneg ..) (le_add_of_nonneg_right (by positivity))

theorem turn_semi {σ : Type} [Fintype σ] [DecidableEq σ] {U : Mat σ} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (Z Z' : Mat σ) : ‖turnBy U Z-Z'‖ ≤ ‖U*Z-Z'*U‖ := by
  have k₁ : turnBy U Z-Z' = (U*Z-Z'*U)*Uᴴ := by
    rw [turnBy,Matrix.sub_mul,Matrix.mul_assoc Z',hU.1,Matrix.mul_one]
  rw [k₁]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [l2_opNorm_conjTranspose]
  exact norm_isometry hU.2

/-- The rows of one register move the energy with the first end term to the energy with the second end term. -/
theorem pattern_train (hη : Isotropic η S) (hB : P₀.Boundary η f κ m) {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p s : ℕ} {b u : ℝ}
    (hR : Ready L ((P₀.tagged κ).size L) b p s) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : 4 ≤ s) (hp : 0 < p) (he : 0 < e) (hl : 2*p*r+1 ≤ e)
    (hm : m+1 ≤ e) (hL : 2*e+1 ≤ L) {n x : ℕ} (hx : e ≤ x) (hxn : x ≤ n+1) :
    ‖turnBy (rowMatrix (h.steps hw hR hu e (n+1)) 0 x) (siteHom _ _ (energyBefore η n x)+h.enter hw hR hu f e n)-(siteHom _ _ (energyBefore η n x)+h.leave hw hR hu f e n x)‖ ≤
      (2*(n+1 : ℕ)+1)*trainPrice P₀ κ η f L p e/(s : ℝ)^p := by
  let K := (P₀.tagged κ).size L
  let U := h.units hw hR (n+1)
  let ν := fun a : ℕ => ((none : Option γ),a)
  let B := 4*Cartesian.Family.variationCost L K+2*f.size
  have ho := hB.open hη n
  have ht := h.tested hw (n+1)
  have hW := (P₀.tagged κ).windows (n+1) L
  have hv := Cartesian.Family.variationCost_nonneg L K
  have hf := f.size_nonneg
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (by have := hs; omega : 1 ≤ s)
  have hr₀ : 0 < r := Nat.one_pos.trans_le (hw none)
  have hq := windowPrice_nonneg η f L p K
  have hε : 0 ≤ windowPrice η f L p K/(s:ℝ)^p := by positivity
  have h₀ (a b : ℕ) : ‖startTerm U hu ν f e a‖+‖stopTerm U hu ν f e b‖ ≤ B :=
    (ends_size U hu ν f ht hW hR hs (by omega) ha a b).trans (add_le_add (div_le_self (by positivity) hs') le_rfl)
  have h₁ := interval_train_to (η:=η) (X:=startTerm U hu ν f e) (Y:=stopTerm U hu ν f e) (P:=U.realRows hu) (e:=e) (L:=e) (x:=x) (B:=B) (ho.toRealSpins.local_rows ht U hu)
    (window_consistency ht hW U hR he (by omega) hL ha η f) he hε (by positivity) (by omega) hx hxn
    fun l j hj hl' hu' => ⟨ho.train ht hW U hR hs hu ha hp hr₀ hl hm hl' hj (by omega),h₀ l j⟩
  dsimp only at h₁
  rw [interval_before] at h₁
  have hU := rowMatrix_unit (T:=h.steps hw hR hu e (n+1)) 0 x
  refine (turn_semi hU _ _).trans (h₁.trans ?_)
  have hx' : (x:ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast hxn
  rw [trainPrice,mul_div_assoc,mul_div_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_right (by linarith) ?_
  positivity

/-- The terms of the completion change by nearly the same amount if the rows of a chain are replaced by the rows of a few sites at an end. -/
theorem pattern_short {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p s : ℕ} {b u : ℝ}
    (hR : Ready L ((P₀.tagged κ).size L) b p s) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hp : 0 < p) (hl : 2*p*r+1 ≤ e) (hL : 2*e+1 ≤ L) {n x : ℕ} (hx : e ≤ x) (hxn : x ≤ n+1) :
    let T := h.steps hw hR hu e (n+1)
    let A : Joint (SymIdx 2 s) d (n+1) := siteHom _ _ (siteOp n 0 f.first)
    let B : Joint (SymIdx 2 s) d (n+1) := siteHom _ _ (siteOp n (x-1) f.last)
    ‖turnBy (rowMatrix T 0 x)ᴴ A-turnBy (rowMatrix T 0 e)ᴴ A‖ ≤ (2*(n+1 : ℕ)+1)*trainPrice P₀ κ η f L p e/(s : ℝ)^p ∧
      ‖turnBy (rowMatrix T 0 x) B-turnBy (rowMatrix T (x-e) x) B‖ ≤ (2*(n+1 : ℕ)+1)*trainPrice P₀ κ η f L p e/(s : ℝ)^p := by
  intro T A B
  let K := (P₀.tagged κ).size L
  let U := h.units hw hR (n+1)
  have ho := (P₀.tagged κ).realSpins n
  have ht := h.tested hw (n+1)
  have hW := (P₀.tagged κ).windows (n+1) L
  have hr₀ : 0 < r := Nat.one_pos.trans_le (hw none)
  have hpr : 0 < 2*p*r := by positivity
  let c := Cartesian.Family.cost L p K
  have hc : 0 ≤ c := Cartesian.Family.cost_nonneg L p K
  have hf := f.size_nonneg
  have hε : 0 ≤ c/(s:ℝ)^p := by positivity
  have hq (l i : ℕ) (h₁ : l+(e-1) ≤ i) (_ : i < x) (h₂ : i ≤ l+e) : ‖(quotient (U.realRows hu) l i : Joint (SymIdx 2 s) d (n+1))-quotient (U.realRows hu) (i-(e-1)) i‖ ≤ c/(s:ℝ)^p :=
    U.difference ht hW hR (d:=e-1) (by omega) (by omega) hu ha h₁ (by omega)
  have h₁ := Kpz.Yangian.Corrected.Window.first_turn (U:=U.realRows hu) (a:=A) (e:=e) (x:=x) (by omega) hx hε hq fun i k hi => ho.row_site ht U hu f.first (.inl hi)
  have h₂ := Kpz.Yangian.Corrected.Window.last_turn (U:=U.realRows hu) (b:=B) (e:=e) (x:=x) (by omega) hx hq fun i k hk => ho.row_site ht U hu f.last (.inr (by omega))
  have h₃ : ‖A‖ ≤ f.size := (norm_siteHom _ _).trans ((siteOp_norm _ _ _).trans (le_add_of_nonneg_right (norm_nonneg _)))
  have h₄ : ‖B‖ ≤ f.size := (norm_siteHom _ _).trans ((siteOp_norm _ _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have h₅ : 2*c*f.size ≤ trainPrice P₀ κ η f L p e := by
    refine le_trans ?_ (trainPrice_le η f L p e)
    have k₁ : 0 ≤ Cartesian.Family.trainPrice L p K (L*‖η.h‖+f.size) := hc.trans (Cartesian.Family.price_le _ _ _ (by positivity))
    have k₂ : 2*c*f.size ≤ 2*((L:ℝ)+1)*c*f.size := by
      have : (1:ℝ) ≤ (L:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg L)
      calc _ = 2*1*c*f.size := by ring
        _ ≤ _ := by gcongr
    exact k₂.trans (le_add_of_nonneg_left k₁)
  have h₆ (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 2*(n+1 : ℕ)+1) : y*(2*c*f.size)/(s:ℝ)^p ≤ (2*(n+1 : ℕ)+1)*trainPrice P₀ κ η f L p e/(s : ℝ)^p := by
    refine div_le_div_of_nonneg_right (mul_le_mul hy' h₅ (by positivity) (by positivity)) (by positivity)
  have hx' : (x:ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast hxn
  constructor
  · rw [turnBy,turnBy,conjTranspose_conjTranspose,conjTranspose_conjTranspose]
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (le_trans (le_of_eq ?_) (h₆ x (Nat.cast_nonneg x) (by linarith))))
    ring
  · refine h₂.trans ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans (le_trans (le_of_eq ?_) (h₆ 1 zero_le_one (by linarith [(Nat.cast_nonneg (n+1) : (0:ℝ) ≤ (n+1 : ℕ))]))))
    ring

/-- The term of a register at the first sites consists of a term of the size of the inverse of the register and of the change of the completion. -/
theorem enter_split {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p s : ℕ} {b u : ℝ} (hR : Ready L ((P₀.tagged κ).size L) b p s) (hu : |u| ≤ 1/2) (n : ℕ) :
    h.enter hw hR hu f e n-(siteHom _ _ (siteOp n 0 f.first)-turnBy (rowMatrix (h.steps hw hR hu e (n+1)) 0 e)ᴴ (siteHom _ _ (siteOp n 0 f.first))) =
      ((P₀.tagged κ).family (n+1)).entrance ((P₀.tagged κ).inside (n+1)) p s e 0 u (none,0) := by
  let U := h.units hw hR (n+1)
  have k₁ : rowMatrix (h.steps hw hR hu e (n+1)) 0 e = (U.realRows hu 0 (0+e) : Joint (SymIdx 2 s) d (n+1)) := by
    rw [Nat.zero_add]
    exact congrArg Subtype.val (Kpz.Yangian.Corrected.Window.row_window (e:=e) (fun l => Subtype.ext (U.elsewhere l l (by omega) u)) (Nat.zero_le e) (by omega))
  rw [k₁,turnBy,conjTranspose_conjTranspose]
  exact add_sub_cancel_right _ _

/-- The end terms differ from the change of the completion by terms of the size of the inverse of the register. -/
theorem pattern_near {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p s : ℕ} {b u : ℝ}
    (hR : Ready L ((P₀.tagged κ).size L) b p s) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : 4 ≤ s) (hL : 2*e+1 ≤ L) (n x : ℕ) :
    let T := h.steps hw hR hu e (n+1)
    let A : Joint (SymIdx 2 s) d (n+1) := siteHom _ _ (siteOp n 0 f.first)
    let B : Joint (SymIdx 2 s) d (n+1) := siteHom _ _ (siteOp n (x-1) f.last)
    ‖h.enter hw hR hu f e n-(A-turnBy (rowMatrix T 0 e)ᴴ A)‖ ≤ registerCost (P₀.tagged κ) L p e/s ∧ ‖h.leave hw hR hu f e n x-(B-turnBy (rowMatrix T (x-e) x) B)‖ ≤ registerCost (P₀.tagged κ) L p e/s := by
  intro T A B
  let U := h.units hw hR (n+1)
  have hub : ‖(u:ℂ)‖ < b := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith [hR.positive]
  have h₀ := (h.tested hw (n+1)).placement_size ((P₀.tagged κ).windows (n+1) L) hR hs (w:=e) (by omega) hub 0 x (none,0) (none,x-1)
  have h₁ := h₀.trans (div_le_div_of_nonneg_right (registerCost_parts (P:=P₀.tagged κ) L p e).2.2 (Nat.cast_nonneg s))
  have hU : ∀ l, U.realRows hu l l = 1 := fun l => Subtype.ext (U.elsewhere l l (by omega) u)
  have k₂ : rowMatrix T (x-e) x = (U.realRows hu (x-e) x : Joint (SymIdx 2 s) d (n+1)) := congrArg Subtype.val (Kpz.Yangian.Corrected.Window.row_window (e:=e) hU (Nat.sub_le x e) (by omega))
  constructor
  · rw [enter_split h hw hR hu n]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h₁
  · have e₁ : h.leave hw hR hu f e n x-(B-turnBy (rowMatrix T (x-e) x) B) = ((P₀.tagged κ).family (n+1)).exitTerm ((P₀.tagged κ).inside (n+1)) p s e x u (none,x-1) := by
      rw [k₂,turnBy]
      exact add_sub_cancel_right _ _
    rw [e₁]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h₁

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι)

/-- The end terms of the registers for a correction with a boundary equation. -/
def patternEnds (hη : Isotropic η S) (hB : P₀.Boundary η f κ m) {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p : ℕ} {b u : ℝ}
    (hR : ∀ i, Ready L ((P₀.tagged κ).size L) b p (R.size i)) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : ∀ i, 4 ≤ R.size i) (hp : 0 < p) (he : 0 < e) (hl : 2*p*r+1 ≤ e)
    (hm : m+1 ≤ e) (hL : 2*e+1 ≤ L) (n : ℕ) :
    RegisterEnds (patternRows R h hw hR hu ha hs hp he (by omega) hL) η n (fun i => (2*(n+1 : ℕ)+1)*trainPrice P₀ κ η f L p e/(R.size i : ℝ)^p) f.size where
  enter i := h.enter hw (hR i) hu f e n
  leave i x := if 0 < x then h.leave hw (hR i) hu f e n x else 0
  first := siteOp n 0 f.first
  last x := if 0 < x then siteOp n (x-1) f.last else 0
  enter_herm i := h.enter_herm hw (hR i) hu f e n
  leave_herm i x := by
    split_ifs
    · exact h.leave_herm hw (hR i) hu f e n x
    · exact conjTranspose_zero
  enter_sites i y hy := h.enter_sites hw (hR i) hu f he (by rw [mem_between] at hy; omega)
  leave_sites i x := by
    split_ifs with hx
    · exact fun y hy => h.leave_sites hw (hR i) hu f he hx (by rw [mem_between] at hy; omega)
    · exact OnSites.zero
  first_sites y hy := siteOp_outside f.first (by rw [mem_between] at hy; omega)
  last_sites x y hy := by
    split_ifs with hx
    · exact siteOp_outside f.last (by rw [mem_between] at hy; omega)
    · exact fun a c => by simp
  first_herm := siteOp_star _ _ f.first_herm
  last_herm x := by
    split_ifs
    · exact siteOp_star _ _ f.last_herm
    · exact conjTranspose_zero
  first_norm := (siteOp_norm _ _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  last_norm x := by
    split_ifs
    · exact (siteOp_norm _ _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
    · exact norm_zero.trans_le f.size_nonneg
  enter_near i := (pattern_near h hw (hR i) hu ha (hs i) hL n 0).1
  leave_near i x := by
    split_ifs
    · exact (pattern_near h hw (hR i) hu ha (hs i) hL n x).2
    · simpa [turnBy] using div_nonneg (registerCost_parts (P:=P₀.tagged κ) L p e).1 (Nat.cast_nonneg (R.size i))
  first_short hn i := (pattern_short (η:=η) (f:=f) h hw (hR i) hu ha hp hl hL hn le_rfl).1
  last_short i x hx hxn := by
    rw [ite_eq_left (he.trans_le hx)]
    exact (pattern_short (η:=η) (f:=f) h hw (hR i) hu ha hp hl hL hx hxn).2
  train i x hx hxn := by
    rw [ite_eq_left (he.trans_le hx)]
    exact pattern_train hη hB h hw (hR i) hu ha (hs i) hp he hl hm hL hx hxn

end Ends

end Kpz.ThermalCorrected
