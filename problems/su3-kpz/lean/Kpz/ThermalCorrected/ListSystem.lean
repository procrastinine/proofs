import Kpz.ThermalCorrected.ListEnds
import Kpz.YangianCorrected.RotorCommute

/-!
# The energies at the cuts for a list of registers

In the coordinates of the rows before a cut, the energy with the incoming term is the energy of the chain with an additional term near the cut. The
additional term is bounded and almost commutes with the entries of the rotation matrix of the list. This gives a cut system for each list of registers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace Nat
namespace Kpz.ThermalCorrected
open StringAtlas
attribute [local instance 100] LieRing.ofAssociativeRing

section Turn
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem turn_change {U U' X : Mat ι} (h : Uᴴ*U = 1) (h' : U'ᴴ*U' = 1) : ‖turnBy U X-turnBy U' X‖ ≤ 2*‖U-U'‖*‖X‖ := by
  have h₁ : turnBy U X-turnBy U' X = (U-U')*X*Uᴴ+U'*X*(U-U')ᴴ := by
    rw [turnBy,turnBy,conjTranspose_sub]
    noncomm_ring
  have h₂ : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry h
  have h₃ : ‖U'‖ ≤ 1 := norm_isometry h'
  have h₄ : ‖(U-U')*X*Uᴴ‖ ≤ ‖U-U'‖*‖X‖*1 := (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) h₂ (norm_nonneg _) (by positivity))
  have h₅ : ‖U'*X*(U-U')ᴴ‖ ≤ 1*‖X‖*‖U-U'‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))) (norm_nonneg _)
  rw [h₁]
  refine (norm_add_le _ _).trans ((add_le_add h₄ h₅).trans_eq (by ring))

/-- The commutator with a conjugated operator. -/
theorem turn_bracket {F U X : Mat ι} (h : Uᴴ*U = 1) (hc : Commute F X) : ‖⁅F,turnBy U X⁆‖ ≤ 2*‖X‖*‖⁅F,U⁆‖ := by
  have h' : U*Uᴴ = 1 := mul_eq_one_comm.mp h
  have h₁ : ⁅F,turnBy U X⁆ = ⁅F,U⁆*X*Uᴴ-turnBy U X*⁅F,U⁆*Uᴴ := by
    have k₁ : turnBy U X*⁅F,U⁆*Uᴴ = U*X*(Uᴴ*F*(U*Uᴴ))-U*X*((Uᴴ*U)*F*Uᴴ) := by
      rw [turnBy,Ring.lie_def]
      noncomm_ring
    have k₂ : U*(F*X)*Uᴴ = U*(X*F)*Uᴴ := by rw [hc.eq]
    rw [k₁,h',h,turnBy,Ring.lie_def,Ring.lie_def]
    simp only [Matrix.mul_one,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc] at k₂ ⊢
    rw [k₂]
    abel
  have h₂ : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry h
  have h₃ : ‖⁅F,U⁆*X*Uᴴ‖ ≤ ‖⁅F,U⁆‖*‖X‖*1 := (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) h₂ (norm_nonneg _) (by positivity))
  have h₄ : ‖turnBy U X*⁅F,U⁆*Uᴴ‖ ≤ ‖X‖*‖⁅F,U⁆‖*1 := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans_eq ?_) h₂ (norm_nonneg _) (by positivity))
    rw [turnBy_norm_eq h]
  rw [h₁]
  refine (norm_sub_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))

theorem herm_near {A B : Mat ι} (h : Bᴴ = B) : ‖Train.herm A-B‖ ≤ ‖A-B‖ := by
  have h₁ : Train.herm A-B = Train.herm (A-B) := by
    rw [Train.herm,Train.herm,conjTranspose_sub,h]
    module
  rw [h₁]
  exact Train.herm_le _

end Turn

section Sum
variable {d n : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The sum of the first terms is bounded. -/
theorem Terms.sum_bound {x y e : ℕ} {b D : ℝ} {𝔠 : Set (Mat Ω)} {A : ℕ → Joint Ω d n} (h : Terms x y e b D 𝔠 A) (hb : 0 ≤ b) (hD : 0 ≤ D) {K : ℕ}
    (hK : (K+2)*e ≤ x) : OnSites (between n (x-(K+1)*e) y) (∑ k ∈ range (K+1), A k) ∧ ‖∑ k ∈ range (K+1), A k‖ ≤ b*Real.exp D := by
  have h₁ (k : ℕ) (hk : k ∈ range (K+1)) : (k+2)*e ≤ x ∧ (k+1)*e ≤ (K+1)*e := by
    have := mem_range.mp hk
    exact ⟨(Nat.mul_le_mul_right e (by omega)).trans hK,Nat.mul_le_mul_right e (by omega)⟩
  constructor
  · exact OnSites.sum _ fun k hk => (h.inside k (h₁ k hk).1).1.mono (between_mono (Nat.sub_le_sub_left (h₁ k hk).2 x) le_rfl)
  · refine (norm_sum_le_of_le _ fun k hk => (h.inside k (h₁ k hk).1).2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hD _) hb

end Sum

section System
variable {d k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀)

/-- The additional term of the energy at a cut. It contains the bond at the cut without a given operator `b` near the cut. -/
def cutTerm (η : Bond d) {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ} (b : Obs d (n+1)) (T : Steps (Joint Ω d (n+1))) (A : ℕ → Joint Ω d (n+1)) (h k x : ℕ) : Joint Ω d (n+1) :=
  Train.herm (∑ j ∈ range (h+1), A j)+(turnBy (rowMatrix T (x-k) x) (siteHom _ _ (energyNear η n x x-b))-siteHom _ _ (energyNear η n x x-b))

variable {μ : ℝ}

/-- The bond at a cut without an operator on the last sites acts near the cut. -/
theorem cut_bond_sites (η : Bond d) (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {n e x : ℕ} (he : 1 ≤ e) {b : Obs d (n+1)} (hb : ∀ y ∉ between (n+1) (x-e) x, (siteMU y).Comm b) :
    OnSites (between (n+1) (x-e) (x+1)) (siteHom Ω (Cfg d (n+1)) (energyNear η n x x-b)) := by
  have k₁ := (near_sites η (n:=n) Ω x x).neg
  rw [neg_neg] at k₁
  rw [map_sub]
  exact (k₁.mono (between_mono (by omega) le_rfl)).sub ((RegisterEnds.site_sites hb).mono (between_mono le_rfl (Nat.le_succ x)))

theorem cut_bond_norm (η : Bond d) (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {n x : ℕ} {b : Obs d (n+1)} (hb : ‖b‖ ≤ μ) : ‖siteHom Ω (Cfg d (n+1)) (energyNear η n x x-b)‖ ≤ ‖η.h‖+2*μ := by
  have k₁ := near_norm η (n:=n) Ω x x
  rw [norm_neg,Nat.sub_self,Nat.zero_add,Nat.cast_one,one_mul] at k₁
  have k₂ : 0 ≤ μ := (norm_nonneg _).trans hb
  rw [map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add k₁ ((norm_siteHom Ω _).trans hb)).trans ?_)
  linarith

private theorem cut_regroup {A : Type} [AddCommGroup A] {w w' p f g o y a a' s z z₀ z₁ z₂ c : A} (h₁ : w' = p+f+z₀+a') (h₂ : c = g+f+(z+a)+(s+(z₂-z))) :
    w-c = (w-w')+(p-(g+o))+(o-(y+(a-a')))-(s-y)+(z₀-z₁)+(z₁-z₂) := by
  subst h₁ h₂
  abel

/-- The energy at one cut in the coordinates of the rows before the cut. -/
theorem cut_near (η : Bond d) {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e n : ℕ} {c : ℝ} {P : RegisterRows R d e c} {τ : ι → ℝ}
    (E : RegisterEnds P η n τ μ) {L : List ι} (hL : L.Nodup) (h : ℕ) (hD : P.load L ≤ 1) (hk : (h+2)*e ≤ k) (he : 1 ≤ e) {x : ℕ} (hx : k ≤ x) (hxL : L.length*e ≤ x) (hxn : x ≤ n)
    {A : ℕ → Joint Ω d (n+1)} (hA : Expands A (P.load L) (P.load L) h (E.departures x L)) :
    ‖turnBy (rowMatrix (Window.truncate (P.list (n+1) L) ((h+2)*e)) 0 x) (siteHom _ _ (bondEnergy η univ)+E.incoming L)-
      cutEnergy η Ω (cutTerm η (E.last x) (Window.truncate (P.list (n+1) L) ((h+2)*e)) A h k x)‖ ≤
      2*(L.map τ).sum+(10*(‖η.h‖+2*μ)+5)*(n+1 : ℕ)^2*P.load L^(h+1) := by
  let T := Window.truncate (P.list (n+1) L) ((h+2)*e)
  let V (a : ℕ) : Joint Ω d (n+1) := (P.list (n+1) L a x : Joint Ω d (n+1))
  let Hb : Joint Ω d (n+1) := siteHom _ _ (energyBefore η n x)
  let Ha : Joint Ω d (n+1) := siteHom _ _ (energyAfter η n x)
  let b : Joint Ω d (n+1) := siteHom _ _ (E.last x)
  let Z : Joint Ω d (n+1) := siteHom _ _ (energyNear η n x x-E.last x)
  let X := E.incoming L
  let Y := E.departures x L
  let O := E.outgoing x L
  let D := P.load L
  let q := D^(h+1)/((h+1)! : ℝ)
  have hD₀ : 0 ≤ D := P.load_nonneg L
  have hq : 0 ≤ q := by positivity
  have hqD : q ≤ D^(h+1) := div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hμ := E.size_nonneg
  obtain ⟨M,hM⟩ : ∃ M, M = ‖η.h‖+2*μ := ⟨_,rfl⟩
  have hη : 0 ≤ M := by rw [hM]; positivity
  have hN : (1 : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hV := P.listRow (n+1) hL
  have hu (a : ℕ) : (V a)ᴴ*V a = 1 := (RegisterEnds.list_unit L a x).2
  have hT (a : ℕ) : (rowMatrix T a x)ᴴ*rowMatrix T a x = 1 := (rowMatrix_unit (T:=T) a x).2
  have hc (a : ℕ) (ha : a ≤ x) : ‖rowMatrix T a x-V a‖ ≤ (n+1 : ℕ)*(2*q) := by
    refine (hV.close hD₀ h ha (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show x-a ≤ n+1 by omega)) (by positivity)
  -- the parts of the energy
  have he' : e ≤ x := (Nat.le_mul_of_pos_left e (Nat.succ_pos _)).trans (hk.trans hx)
  have hZs : OnSites (between (n+1) (x-e) (x+1)) Z := cut_bond_sites η Ω he (E.last_sites x)
  have hZn : ‖Z‖ ≤ M := hM ▸ cut_bond_norm η Ω (E.last_norm x)
  have hsum : siteHom Ω (Cfg d (n+1)) (bondEnergy η univ) = Hb+Ha+(Z+b) := by
    have k₁ : siteHom Ω (Cfg d (n+1)) (energyNear η n x x) = Z+b := by simp only [Z,b,map_sub,sub_add_cancel]
    rw [← energy_parts η (n:=n) (le_refl x),map_add,map_add,k₁]
  have hHa : turnBy (V 0) Ha = Ha := by
    have k₁ : Commute (V 0) Ha := (hV.support 0 x (Nat.zero_le x)).commute_physical fun j hj =>
      (outer_energy η (n:=n) x 0).after j (by rw [mem_between] at hj; omega)
    rw [turnBy,k₁.eq,Matrix.mul_assoc,mul_eq_one_comm.mp (hu 0),Matrix.mul_one]
  -- the energy before the cut
  have h₁ : ‖turnBy (V 0) (Hb+X)-(Hb+O)‖ ≤ (L.map τ).sum := E.list_train hL he' hxL (by omega)
  have h₁' : ‖O-(Y+(b-turnBy (V 0) b))‖ ≤ (L.map τ).sum := E.outgoing_near he' (by omega) L
  -- the outgoing term
  have h₂ : ‖Train.herm (∑ j ∈ range (h+1), A j)-Y‖ ≤ q := by
    refine (herm_near (E.departures_herm x L)).trans ?_
    rw [norm_sub_rev]
    refine hA.trans ?_
    exact mul_le_of_le_one_left hq hD
  -- the bond at the cut
  have h₃ : ‖turnBy (V 0) Z-turnBy (V (x-k)) Z‖ ≤ 2*(M*q) := by
    obtain ⟨B,-,-,k₂⟩ := list_terms P hL (Nat.le_succ x) (by omega : x ≤ n+1) hZs hZn fun i _ F => aux_site_comm _ _ |>.symm
    have k₃ := k₂ 0 h (by omega)
    have k₄ := k₂ (x-k) h (by omega)
    have k₅ := norm_sub_le_norm_sub_add_norm_sub (turnBy (V 0) Z) (∑ j ∈ range (h+1), B j) (turnBy (V (x-k)) Z)
    rw [norm_sub_rev (∑ j ∈ range (h+1), B j)] at k₅
    have k₆ : ‖turnBy (V 0) Z-∑ j ∈ range (h+1), B j‖ ≤ M*q := k₃
    have k₇ : ‖turnBy (V (x-k)) Z-∑ j ∈ range (h+1), B j‖ ≤ M*q := k₄
    linarith
  -- the rows with a bounded memory
  have hE : ‖siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X‖ ≤ (n+1 : ℕ)*(M+1) := by
    have k₁ : ‖siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)‖ ≤ n*‖η.h‖ := by
      refine (norm_siteHom Ω _).trans ((bondEnergy_norm η _).trans_eq ?_)
      rw [card_univ,Fintype.card_fin]
    have k₂ : (L.length : ℝ) ≤ n+1 := by exact_mod_cast (Nat.le_mul_of_pos_right _ he).trans (hxL.trans (hxn.trans (Nat.le_succ n)))
    have k₃ : ‖X‖ ≤ 1+2*μ*(n+1) := (E.incoming_norm L).trans (add_le_add hD (mul_le_mul_of_nonneg_left k₂ (by positivity)))
    refine (norm_add_le _ _).trans ((add_le_add k₁ k₃).trans ?_)
    rw [hM]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n),norm_nonneg η.h]
  have h₄ : ‖turnBy (rowMatrix T 0 x) (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X)-turnBy (V 0) (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X)‖ ≤
      2*((n+1 : ℕ)*(2*q))*((n+1 : ℕ)*(M+1)) := by
    refine (turn_change (hT 0) (hu 0)).trans ?_
    have := hc 0 (Nat.zero_le x)
    gcongr
  have h₅ : ‖turnBy (V (x-k)) Z-turnBy (rowMatrix T (x-k) x) Z‖ ≤ 2*((n+1 : ℕ)*(2*q))*M := by
    refine (turn_change (hu _) (hT _)).trans ?_
    have := hc (x-k) (Nat.sub_le x k)
    rw [norm_sub_rev] at this
    gcongr
  have h₆ : turnBy (rowMatrix T 0 x) (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X)-cutEnergy η Ω (cutTerm η (E.last x) T A h k x) =
      (turnBy (rowMatrix T 0 x) (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X)-turnBy (V 0) (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X))+
      (turnBy (V 0) (Hb+X)-(Hb+O))+(O-(Y+(b-turnBy (V 0) b)))-(Train.herm (∑ j ∈ range (h+1), A j)-Y)+(turnBy (V 0) Z-turnBy (V (x-k)) Z)+
      (turnBy (V (x-k)) Z-turnBy (rowMatrix T (x-k) x) Z) := by
    have k₁ : turnBy (V 0) (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X) = turnBy (V 0) (Hb+X)+Ha+turnBy (V 0) Z+turnBy (V 0) b := by
      rw [hsum,show Hb+Ha+(Z+b)+X = (Hb+X)+Ha+(Z+b) by abel,turnBy_add,turnBy_add,hHa,turnBy_add (V 0) Z b,← add_assoc]
    have k₂ : cutEnergy η Ω (cutTerm η (E.last x) T A h k x) = Hb+Ha+(Z+b)+(Train.herm (∑ j ∈ range (h+1), A j)+(turnBy (rowMatrix T (x-k) x) Z-Z)) := by
      rw [cutEnergy,hsum]
      rfl
    exact cut_regroup k₁ k₂
  change ‖turnBy (rowMatrix T 0 x) (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X)-cutEnergy η Ω (cutTerm η (E.last x) T A h k x)‖ ≤ _
  rw [h₆]
  have h₇ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₄ h₁)) h₁')) h₂)) h₃)) h₅)
  refine h₇.trans ?_
  rw [← hM]
  have k₁ : (1 : ℝ) ≤ (n+1 : ℕ)^2 := one_le_pow₀ hN
  have k₂ : ((n+1 : ℕ) : ℝ) ≤ (n+1 : ℕ)^2 := by nlinarith
  have k₃ : (10*M+5)*(n+1 : ℕ)^2*q ≤ (10*M+5)*(n+1 : ℕ)^2*D^(h+1) := by gcongr
  have k₄ : 0 ≤ q*((n+1 : ℕ)^2-1) := mul_nonneg hq (by linarith)
  have k₅ : 0 ≤ M*q*((n+1 : ℕ)^2-1) := mul_nonneg (by positivity) (by linarith)
  have k₆ : 0 ≤ M*q*((n+1 : ℕ)^2-(n+1 : ℕ)) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- The additional term acts near the cut, is Hermitian and has a bounded norm. -/
theorem cutTerm_basic (η : Bond d) {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e n : ℕ} {c : ℝ} {P : RegisterRows R d e c}
    {b : Obs d (n+1)} (hbn : ‖b‖ ≤ μ) {L : List ι} (hL : L.Nodup) (h : ℕ) (hD : P.load L ≤ 1) (hk : (h+2)*e ≤ k) (he : 1 ≤ e) {x : ℕ} (hx : k ≤ x) (hbs : ∀ y ∉ between (n+1) (x-e) x, (siteMU y).Comm b) (hbh : bᴴ = b)
    {A : ℕ → Joint Ω d (n+1)} {𝔠 : Set (Mat Ω)} (hA : Terms x x e (P.load L) (P.load L) 𝔠 A) :
    let T := Window.truncate (P.list (n+1) L) ((h+2)*e)
    (cutTerm η b T A h k x)ᴴ = cutTerm η b T A h k x ∧ OnSites (between (n+1) (x-k) (x+1)) (cutTerm η b T A h k x) ∧ ‖cutTerm η b T A h k x‖ ≤ 3+2*‖η.h‖+6*μ ∧
      ‖Train.herm (∑ j ∈ range (h+1), A j)‖ ≤ 3*P.load L := by
  intro T
  let Z : Joint Ω d (n+1) := siteHom _ _ (energyNear η n x x-b)
  have hD₀ : 0 ≤ P.load L := P.load_nonneg L
  have hT := (P.listRow (n+1) hL).system ((h+2)*e)
  have hu : (rowMatrix T (x-k) x)ᴴ*rowMatrix T (x-k) x = 1 := (rowMatrix_unit (T:=T) (x-k) x).2
  obtain ⟨h₁,h₂⟩ := hA.sum_bound hD₀ hD₀ (K:=h) (hk.trans hx)
  have hZs : OnSites (between (n+1) (x-k) (x+1)) Z := by
    refine (cut_bond_sites η Ω he hbs).mono (between_mono ?_ le_rfl)
    have : e ≤ (h+2)*e := Nat.le_mul_of_pos_left e (Nat.succ_pos _)
    omega
  have hZn : ‖Z‖ ≤ ‖η.h‖+2*μ := cut_bond_norm η Ω hbn
  have hZh : Zᴴ = Z := by
    have k₁ : (energyNear η n x x)ᴴ = energyNear η n x x := bondEnergy_herm η _
    change (siteHom Ω _ (energyNear η n x x-b))ᴴ = _
    rw [conjTranspose_siteHom,conjTranspose_sub,k₁,hbh]
  have h₃ : ‖Train.herm (∑ j ∈ range (h+1), A j)‖ ≤ 3*P.load L := by
    refine (Train.herm_le _).trans (h₂.trans ?_)
    have k₁ : Real.exp (P.load L) ≤ 3 := (Real.exp_le_exp.mpr hD).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    nlinarith
  refine ⟨?_,?_,?_,h₃⟩
  · change (Train.herm _+(turnBy _ Z-Z))ᴴ = _
    rw [conjTranspose_add,Train.herm_star,conjTranspose_sub,← turnBy_star,hZh]
    rfl
  · refine OnSites.add ?_ ((turn_sites ((hT.sites (Nat.sub_le x k)).mono (between_mono le_rfl (Nat.le_succ x))) hZs).sub hZs)
    have k₁ : OnSites (between (n+1) (x-k) (x+1)) (∑ j ∈ range (h+1), A j) := by
      refine h₁.mono (between_mono (Nat.sub_le_sub_left ?_ x) (Nat.le_succ x))
      exact (Nat.mul_le_mul_right e (Nat.le_succ _)).trans hk
    exact (k₁.add k₁.star).smul _
  · refine (norm_add_le _ _).trans ?_
    have k₁ : ‖turnBy (rowMatrix T (x-k) x) Z-Z‖ ≤ 2*(‖η.h‖+2*μ) := by
      refine (norm_sub_le _ _).trans ?_
      rw [turnBy_norm_eq hu]
      linarith
    have k₂ : 0 ≤ μ := (norm_nonneg _).trans hbn
    exact (add_le_add (h₃.trans (show _ ≤ (3:ℝ) by linarith)) k₁).trans (by linarith)

/-- A list of registers with small total rate gives a cut system. The constants do not depend on the list or on the chain. -/
theorem exists_system (η : Bond d) (h : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hμ : 0 ≤ μ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {R : Registers Ω ι} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c) {z : ℝ} {L : List ι} (hL : L.Nodup), SingleFrames W₁ W₂ W P z L h C₀ → R.weight z L ≤ 1 →
      0 < R.weight z L → P.load L ≤ 1 → (h+2)*e ≤ k → 1 ≤ e → 1 ≤ l → ∀ {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ) {s N : ℕ}, L.length*e ≤ s+k →
        s+N+(k+l)+(h+2)*e ≤ n+1 → Nonempty (CutSystem W₁ W₂ W 64 h C η (R.rotor z L hL) (Window.truncate (P.list (n+1) L) ((h+2)*e)) ((h+2)*e) s N
          (siteHom _ _ (bondEnergy η univ)+E.incoming L) (3+2*‖η.h‖+6*μ) (A*R.weight z L) (2*(L.map τ).sum+A*((n+1 : ℕ)^2*R.weight z L^(h+1)))) := by
  obtain ⟨C,hC,h₁⟩ := exists_frames W₁ W₂ W h hC₀
  obtain ⟨A₁,hA₁,h₂⟩ := W₁.follows_commute (K:=64) (C:=C) (by norm_num) hC
  obtain ⟨M,hM⟩ : ∃ M, M = ‖η.h‖+2*μ := ⟨_,rfl⟩
  have hη : 0 ≤ M := by rw [hM]; positivity
  let A := 6*C₀+2*M*(A₁*(1+C))+(10*M+5)*C₀^(h+1)
  refine ⟨C,hC,A,by positivity,fun {Ω ι} _ _ _ {R e c} P {z L} hL hS hδ₁ hδ hD hk he hl {n τ} E {s N} hs hn => ?_⟩
  let δ := R.weight z L
  let T := Window.truncate (P.list (n+1) L) ((h+2)*e)
  let G := R.rotor z L hL
  have hD₀ := P.load_nonneg L
  have hDδ : P.load L ≤ C₀*δ := by
    have k₁ : P.load L ≤ (L.map fun i => C₀*R.rate z i).sum := List.sum_le_sum fun i hi => hS.load i hi
    refine k₁.trans_eq ?_
    rw [List.sum_map_mul_left]
    rfl
  have hF (x : Fin N) := h₁ P hL hS hδ₁ hδ (n:=n+1) (o:=s+x) (by have := x.isLt; omega)
  choose B hB hB' using fun x : ℕ => fun hx : x ≤ n+1 => E.departures_terms hL (x:=x) hx
  let B' (x : ℕ) : ℕ → Joint Ω d (n+1) := if hx : x ≤ n+1 then B x hx else 0
  have hB₁ (x : ℕ) (hx : x ≤ n+1) : B' x = B x hx := dite_eq_left hx
  let V (x : Fin N) := cutTerm η (E.last (s+x+k)) T (B' (s+x+k)) h k (s+x+k)
  have hb (x : Fin N) := cutTerm_basic η (E.last_norm (s+x+k)) hL h hD hk he (x:=s+x+k) (by omega) (E.last_sites _) (E.last_herm _) (n:=n) (A:=B' (s+x+k)) (𝔠:=R.commutant L)
    (by rw [hB₁ _ (by have := x.isLt; omega)]; exact hB _ _)
  refine ⟨⟨(P.listRow (n+1) hL).system _,hn,fun x => (hF x).some,?_,V,fun x => (hb x).1,fun x => ?_,fun x => (hb x).2.2.1,fun x i j => ?_,fun x => ?_⟩⟩
  · rw [conjTranspose_add,E.incoming_herm,conjTranspose_siteHom,bondEnergy_herm]
  · refine (hb x).2.1.mono (between_mono (by omega) ?_)
    omega
  · let F := auxHom Ω (Cfg d (n+1)) (G.at' 0 i j)
    let y := s+x+k
    let Z : Joint Ω d (n+1) := siteHom _ _ (energyNear η n y y-E.last y)
    let Y := Train.herm (∑ j ∈ range (h+1), B' y j)
    let F' := (hF x).some
    have hxl := x.isLt
    have hZn : ‖Z‖ ≤ M := hM ▸ cut_bond_norm η Ω (E.last_norm y)
    have hF₁ : ‖F‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar Ω (Cfg d (n+1))) _).trans (G.entry_norm i j)
    have k₁ : ‖⁅F,Y⁆‖ ≤ 6*C₀*δ := by
      have l₁ : ‖Y‖ ≤ 3*(C₀*δ) := (hb x).2.2.2.trans (by linarith)
      have l₂ : ‖⁅F,Y⁆‖ ≤ 2*(‖F‖*‖Y‖) := by
        rw [Ring.lie_def]
        exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))
      have l₃ : ‖F‖*‖Y‖ ≤ 1*(3*(C₀*δ)) := mul_le_mul hF₁ l₁ (norm_nonneg _) zero_le_one
      linarith
    have k₂ : Commute F Z := aux_site_comm _ _
    have k₃ : ‖⁅F,rowMatrix T (s+x) y⁆‖ ≤ A₁*(1+C)*δ := by
      have l₁ : rowMatrix T (s+x) y = pad (n+1) (s+x) (F'.V : Joint Ω d k) := F'.left.symm
      have l₂ : F = pad (n+1) (s+x) (auxHom Ω (Cfg d k) (G.at' 0 i j)) := (pad_aux _).symm
      have l₃ : s+x+k ≤ n+1 := by omega
      have l₄ : ⁅F,rowMatrix T (s+x) y⁆ = pad (n+1) (s+x) ⁅auxHom Ω (Cfg d k) (G.at' 0 i j),(F'.V : Joint Ω d k)⁆ := by
        rw [l₁,l₂,Ring.lie_def,Ring.lie_def,map_sub,pad_mul _ _ l₃,pad_mul _ _ l₃]
      rw [l₄,pad_norm l₃]
      have l₅ : 0 ≤ C*(δ*δ^h) := by positivity
      refine (h₂ G hδ.le hδ₁ l₅ F'.first i j).trans ?_
      have l₆ : δ*δ^h ≤ δ := mul_le_of_le_one_right hδ.le (pow_le_one₀ hδ.le hδ₁)
      have l₇ : C*(δ*δ^h) ≤ C*δ := mul_le_mul_of_nonneg_left l₆ hC
      have l₈ := mul_le_mul_of_nonneg_left (add_le_add_right l₇ δ) hA₁
      linarith
    have k₄ : ‖⁅F,turnBy (rowMatrix T (s+x) y) Z⁆‖ ≤ 2*M*(A₁*(1+C)*δ) := by
      refine (turn_bracket (rowMatrix_unit (T:=T) (s+x) y).2 k₂).trans ?_
      have : 0 ≤ A₁*(1+C)*δ := by positivity
      gcongr
    have k₅ : ⁅F,V x⁆ = ⁅F,Y⁆+⁅F,turnBy (rowMatrix T (s+x) y) Z⁆ := by
      have l₁ : V x = Y+(turnBy (rowMatrix T (s+x) y) Z-Z) := by
        change Y+(turnBy (rowMatrix T (s+x+k-k) y) Z-Z) = _
        rw [Nat.add_sub_cancel]
      have l₂ : ⁅F,Z⁆ = 0 := by rw [Ring.lie_def,k₂.eq,sub_self]
      rw [l₁,lie_add,lie_sub,l₂,sub_zero]
    change ‖⁅F,V x⁆‖ ≤ A*δ
    rw [k₅]
    refine (norm_add_le _ _).trans ((add_le_add k₁ k₄).trans ?_)
    have : 0 ≤ (10*M+5)*C₀^(h+1)*δ := by positivity
    simp only [A]
    linarith
  · have hxl := x.isLt
    have k₁ := cut_near η E hL h hD hk he (x:=s+x+k) (by omega) (by omega) (by omega) (A:=B' (s+x+k))
      (by rw [hB₁ _ (by omega)]; exact hB' _ _ h (by omega))
    rw [← hM] at k₁
    refine k₁.trans (add_le_add_right ?_ _)
    have k₂ : P.load L^(h+1) ≤ C₀^(h+1)*δ^(h+1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hD₀ hDδ _
    have k₃ : (10*M+5)*(n+1 : ℕ)^2*P.load L^(h+1) ≤ (10*M+5)*(n+1 : ℕ)^2*(C₀^(h+1)*δ^(h+1)) := by gcongr
    refine k₃.trans ?_
    have k₄ : 0 ≤ (6*C₀+2*M*(A₁*(1+C)))*((n+1 : ℕ)^2*δ^(h+1)) := by positivity
    simp only [A]
    linarith

end System
end Kpz.ThermalCorrected
