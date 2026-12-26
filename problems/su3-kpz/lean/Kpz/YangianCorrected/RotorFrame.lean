import Kpz.YangianCorrected.RotorPairing

/-!
# Comparing the two sides of a cut

A frame contains the matrices of a window with a cut inside: one for the
whole window, one for each of its parts, and the join that relates them. All
bounds are uniform in the frame. An operator B in the past of the cut acts on
the registers and the first part. If B is close to an operator from the
future, then B is close to an operator R on the registers which almost
commutes with the rotor. The difference between R and its conjugate by the
join is then small in a pairing with every regular test.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

section Blocks
variable {α ω : Type} [Fintype α] [DecidableEq α] [Fintype ω] [DecidableEq ω]

theorem amplify_first {ν : Type} [Fintype ν] [DecidableEq ν] (κ : Type) [Fintype κ] [DecidableEq κ]
    (φ : Mat ω →⋆ₐ[ℂ] Mat ν) (F : Mat κ) : amplify κ φ (auxHom κ ω F) = auxHom κ ν F := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have h : (Matrix.of fun u v => auxHom κ ω F (a,u) (b,v) : Mat ω) = F a b•1 := by
    ext u v
    rw [of_apply,auxHom_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul]
  change φ (Matrix.of fun u v => auxHom κ ω F (a,u) (b,v)) i j = _
  rw [h,map_smul,map_one,auxHom_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul]

theorem norm_unit (x y : ω) : ‖(single x y 1 : Mat ω)‖ ≤ 1 := by
  have h₁ (z : ω) : ‖(single z z 1 : Mat ω)‖ ≤ 1 := by
    have h₂ := l2_opNorm_conjTranspose_mul_self (single z z 1 : Mat ω)
    rw [conjTranspose_single,star_one,single_mul_single_same,mul_one] at h₂
    by_contra h₃
    push Not at h₃
    nlinarith
  have h₂ := l2_opNorm_conjTranspose_mul_self (single x y 1 : Mat ω)
  rw [conjTranspose_single,star_one,single_mul_single_same,mul_one] at h₂
  have := h₁ y
  nlinarith [norm_nonneg (single x y 1 : Mat ω)]

/-- The operator norm is at most the sum of the norms of the entries. -/
theorem norm_blocks (M : PairM α ω) : ‖M‖ ≤ ∑ x, ∑ y, ‖blocks M x y‖ := by
  have h : M = ∑ x, ∑ y, auxHom α ω (blocks M x y)*siteHom α ω (single x y 1) := by
    ext ⟨a,u⟩ ⟨b,v⟩
    simp only [Matrix.sum_apply,siteHom_apply,auxHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      kronecker_apply,Matrix.single_apply]
    rw [Finset.sum_eq_single u,Finset.sum_eq_single v]
    · simp only [and_self,ite_true,mul_one]
      rfl
    all_goals simp +contextual
  conv_lhs => rw [h]
  refine norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun y _ => ?_
  refine (norm_mul_le _ _).trans ?_
  have h₁ := (norm_siteHom α (single x y 1 : Mat ω)).trans (norm_unit x y)
  have h₂ : ‖auxHom α ω (blocks M x y)‖ ≤ ‖blocks M x y‖ :=
    NonUnitalStarAlgHom.norm_apply_le (auxStar α ω) _
  exact (mul_le_mul h₂ h₁ (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)

/-- The normalized partial trace over the window. -/
def registerPart (M : PairM α ω) : Mat α := (Fintype.card ω:ℂ)⁻¹•∑ x, blocks M x x

theorem registerPart_star (M : PairM α ω) : registerPart Mᴴ = (registerPart M)ᴴ := by
  rw [registerPart,registerPart,conjTranspose_smul,conjTranspose_sum,star_inv₀,star_natCast]
  rfl

/-- An operator is close to its register part if it almost commutes with the matrix units of the window. -/
theorem registerPart_units [Nonempty ω] (M : PairM α ω) : M-auxHom α ω (registerPart M) =
    (Fintype.card ω:ℂ)⁻¹•∑ x, ∑ y, siteHom α ω (single x y 1)*⁅siteHom α ω (single y x 1),M⁆ := by
  have hn : (Fintype.card ω:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h₁ : ∑ x : ω, ∑ y : ω, siteHom α ω (single x y 1)*(siteHom α ω (single y x 1)*M) = (Fintype.card ω:ℂ)•M := by
    simp only [← Matrix.mul_assoc,← map_mul,single_mul_single_same,mul_one,← Finset.sum_mul,← map_sum]
    have h₂ : ∑ x : ω, ∑ _y : ω, (single x x 1 : Mat ω) = (Fintype.card ω:ℂ)•1 := by
      simp only [Finset.sum_const,Finset.card_univ,← Finset.smul_sum]
      rw [Matrix.sum_single_one,Nat.cast_smul_eq_nsmul]
    rw [h₂,map_smul,map_one,Matrix.smul_mul,Matrix.one_mul]
  have h₂ : ∑ x : ω, ∑ y : ω, siteHom α ω (single x y 1)*(M*siteHom α ω (single y x 1)) =
      (Fintype.card ω:ℂ)•auxHom α ω (registerPart M) := by
    rw [registerPart,map_smul,smul_smul,mul_inv_cancel₀ hn,one_smul]
    ext ⟨a,u⟩ ⟨b,v⟩
    simp only [Matrix.sum_apply,siteHom_apply,auxHom_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,
      Matrix.one_apply,Matrix.single_apply]
    rw [Finset.sum_comm]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true,mul_one]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single u,Finset.sum_eq_single a,Finset.sum_eq_single y,Finset.sum_eq_single b,Finset.sum_eq_single y]
      · simp only [and_self,ite_true,one_mul,mul_one]
        rfl
      all_goals simp +contextual [eq_comm]
    · simp only [huv,ite_false,mul_zero]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun z _ => ?_
      by_cases h₃ : x = u
      · subst h₃
        rw [Finset.sum_eq_zero,mul_zero]
        intro c _
        refine Finset.sum_eq_zero fun z _ => ?_
        simp [huv]
      · simp [h₃]
  simp only [Ring.lie_def,Matrix.mul_sub,Finset.sum_sub_distrib]
  rw [h₁,h₂,← smul_sub,smul_smul,inv_mul_cancel₀ hn,one_smul]

/-- The norm of an operator is at most the sum of the norms of its entries. -/
theorem hs_blocks [Nonempty ω] (M : PairM α ω) : normalizedHS M ≤ ∑ x, ∑ y, normalizedHS (blocks M x y) := by
  have h₁ : hn M ≤ ∑ x, ∑ y, hn (blkM M x y) := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn_nonneg _)
    rw [hn_sq_blkM]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_sq_le_sq_sum_of_nonneg fun y _ => hn_nonneg _).trans ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hn_nonneg _
  have h₂ : 1 ≤ Real.sqrt (Fintype.card ω) := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h₃ : 0 ≤ Real.sqrt (Fintype.card α) := Real.sqrt_nonneg _
  rw [normalizedHS,Fintype.card_prod,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),← div_div]
  refine (div_le_self (div_nonneg (hn_nonneg _) h₃) h₂).trans ?_
  refine (div_le_div_of_nonneg_right h₁ h₃).trans_eq ?_
  simp only [Finset.sum_div]
  rfl

variable [Nonempty α]

theorem registerPart_size [Nonempty ω] (M : PairM α ω) :
    normalizedHS (registerPart M) ≤ Real.sqrt (Fintype.card ω)*normalizedHS M := by
  have hn : (0:ℝ) < Fintype.card ω := by exact_mod_cast Fintype.card_pos
  rw [registerPart,hs_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hn]
  refine (Probe.sum_hs _ _).trans ((Finset.sum_le_sum fun x _ => blocks_hs M x x).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem lie_size [Nonempty ω] (X M : PairM α ω) : normalizedHS ⁅X,M⁆ ≤ 2*‖X‖*normalizedHS M := by
  rw [Ring.lie_def]
  refine (hs_sub _ _).trans ((add_le_add (hs_mul_left _ _) (hs_mul_right _ _)).trans_eq ?_)
  ring

theorem registerPart_near [Nonempty ω] (M : PairM α ω) {e : ℝ}
    (h : ∀ x y, normalizedHS ⁅siteHom α ω (single x y 1),M⁆ ≤ e) :
    normalizedHS (M-auxHom α ω (registerPart M)) ≤ Fintype.card ω*e := by
  have hn : (0:ℝ) < Fintype.card ω := by exact_mod_cast Fintype.card_pos
  rw [registerPart_units,hs_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hn]
  have h₁ (x y : ω) : normalizedHS (siteHom α ω (single x y 1)*⁅siteHom α ω (single y x 1),M⁆) ≤ e := by
    refine (hs_mul_left _ _).trans ((mul_le_of_le_one_left (normalizedHS_nonneg _) ?_).trans (h y x))
    refine (norm_siteHom α _).trans ?_
    exact norm_unit x y
  refine (Probe.sum_hs _ _).trans ((Finset.sum_le_sum fun x _ => (Probe.sum_hs _ _).trans
    (Finset.sum_le_sum fun y _ => h₁ x y)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end Blocks

namespace StringAtlas
open Probe
variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Nonempty ω₁] [Fintype ω₂] [DecidableEq ω₂] [Nonempty ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}

/-- The matrices of a window with a cut. -/
structure Frame (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀)
    (K : ℝ) (h : ℕ) (C : ℝ) where
  α : Type
  [fin : Fintype α]
  [deq : DecidableEq α]
  [ne : Nonempty α]
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1
  G : Rotor α K δ
  U : PairM α (ω₁ × ω₂)
  V : PairM α ω₁
  R : PairM α ω₂
  follows : W.Follows G C (C*(δ*δ^h)) U
  first : W₁.Follows G C (C*(δ*δ^h)) V
  second : W₂.Follows G C (C*(δ*δ^h)) R
  unitary : U*Uᴴ = 1 ∧ Uᴴ*U = 1
  unitary₁ : V*Vᴴ = 1 ∧ Vᴴ*V = 1
  unitary₂ : R*Rᴴ = 1 ∧ Rᴴ*R = 1

attribute [instance] Frame.fin Frame.deq Frame.ne

namespace Frame
variable {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K : ℝ} {h : ℕ} {C : ℝ} (x : Frame W₁ W₂ W K h C)

/-- The frame with an operator on the registers. -/
def probe (F : Mat x.α) : Probe K h := ⟨x.α,x.δ,x.pos,x.small,x.G,F⟩

/-- The join. -/
def J : PairM x.α (ω₁ × ω₂) := joint x.U x.V x.R

omit [Nonempty ω₁] [Nonempty ω₂] in
theorem unit : x.J*x.Jᴴ = 1 ∧ x.Jᴴ*x.J = 1 := joint_unit x.unitary x.unitary₁ x.unitary₂

theorem norm_join : ‖x.J‖ ≤ 1 ∧ ‖x.Jᴴ‖ ≤ 1 :=
  ⟨Rotor.norm_of_unit x.unit.2,by rw [l2_opNorm_conjTranspose]; exact Rotor.norm_of_unit x.unit.2⟩

variable (W₁ W₂ W K h C)

omit [Nonempty ω₁] [Nonempty ω₂] in
theorem small_join (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Frame W₁ W₂ W K h C) (F : Mat x.α) (i j),
    (x.probe F).Tame c (blocks x.Jᴴ i j) ∧ ∀ b, (x.probe F).Small b c (blocks (x.J-1) i j) := by
  obtain ⟨c,hc,h⟩ := join_small (I:=Σ x : Frame W₁ W₂ W K h C, Mat x.α) (P:=fun t => t.1.probe t.2) hC hK
    (fun t => t.1.follows) (fun t => t.1.first) (fun t => t.1.second) (fun t => t.1.unitary)
    (fun t => t.1.unitary₁) (fun t => t.1.unitary₂)
  exact ⟨c,hc,fun x F => h ⟨x,F⟩⟩

/-- Conjugation by the join changes the commutator of a window operator with an operator on the registers by a
small amount. -/
theorem lie_join (x : Frame W₁ W₂ W K h C) (Z : PairM x.α (ω₁ × ω₂)) (F : Mat x.α) :
    normalizedHS ⁅Z,auxHom x.α (ω₁ × ω₂) F⁆ ≤ normalizedHS ⁅x.Jᴴ*Z*x.J,auxHom x.α (ω₁ × ω₂) F⁆+
      2*‖Z‖*normalizedHS ⁅x.J,auxHom x.α (ω₁ × ω₂) F⁆ := by
  let Φ := auxHom x.α (ω₁ × ω₂) F
  have h₁ : ⁅Z,Φ⁆ = x.J*⁅x.Jᴴ*Z*x.J,Φ⁆*x.Jᴴ-⁅Z,⁅x.J,Φ⁆*x.Jᴴ⁆ := by
    have e₁ : x.J*⁅x.Jᴴ*Z*x.J,Φ⁆*x.Jᴴ = (x.J*x.Jᴴ)*Z*(x.J*Φ*x.Jᴴ)-(x.J*Φ*x.Jᴴ)*Z*(x.J*x.Jᴴ) := by
      rw [Ring.lie_def]
      noncomm_ring
    have e₂ : ⁅x.J,Φ⁆*x.Jᴴ = x.J*Φ*x.Jᴴ-Φ*(x.J*x.Jᴴ) := by
      rw [Ring.lie_def]
      noncomm_ring
    rw [e₁,e₂,x.unit.1,Ring.lie_def,Ring.lie_def]
    noncomm_ring
  have hj := x.norm_join
  have h₂ : normalizedHS (⁅x.J,Φ⁆*x.Jᴴ) ≤ normalizedHS ⁅x.J,Φ⁆ :=
    (hs_mul_right _ _).trans (mul_le_of_le_one_right (normalizedHS_nonneg _) hj.2)
  change normalizedHS ⁅Z,Φ⁆ ≤ _
  rw [h₁]
  refine (hs_sub _ _).trans (add_le_add ?_ ((lie_size _ _).trans (by gcongr)))
  refine (hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) hj.2).trans ?_)
  exact (hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _) hj.1)

variable {W₁ W₂ W K h C}

theorem norm_turn (x : Frame W₁ W₂ W K h C) (Z : PairM x.α (ω₁ × ω₂)) : ‖x.Jᴴ*Z*x.J‖ ≤ ‖Z‖ := by
  have hj := x.norm_join
  have h₁ : ‖x.Jᴴ*Z‖ ≤ ‖Z‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hj.2)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hj.1).trans h₁)

theorem turn_lie (x : Frame W₁ W₂ W K h C) {Z B D : PairM x.α (ω₁ × ω₂)} (hZ : Commute D (x.Jᴴ*Z*x.J)) :
    normalizedHS ⁅x.Jᴴ*Z*x.J,B⁆ ≤ 2*‖Z‖*normalizedHS (B-D) := by
  have e₁ : ⁅x.Jᴴ*Z*x.J,B⁆ = ⁅x.Jᴴ*Z*x.J,B-D⁆ := by
    have : ⁅x.Jᴴ*Z*x.J,D⁆ = 0 := by rw [Ring.lie_def,hZ.eq,sub_self]
    rw [lie_sub,this,sub_zero]
  have := normalizedHS_nonneg (B-D)
  have := x.norm_turn Z
  rw [e₁]
  exact (lie_size _ _).trans (by gcongr)

/-- The commutator of B with an operator on the first part. -/
theorem first_lie (x : Frame W₁ W₂ W K h C) {Z B D Φ : PairM x.α (ω₁ × ω₂)} (hZ : Commute D (x.Jᴴ*Z*x.J))
    (hΦ : Commute Z Φ) (hn : ‖Z‖ ≤ 1) :
    normalizedHS ⁅Z,B⁆ ≤ 2*normalizedHS (B-D)+2*normalizedHS ⁅x.J,Φ⁆+4*‖x.J-1‖*normalizedHS (B-Φ) := by
  have hj := x.norm_join
  have e₁ : ⁅Z,B⁆ = x.J*⁅x.Jᴴ*Z*x.J,B⁆*x.Jᴴ-⁅Z,⁅x.J,Φ⁆*x.Jᴴ⁆-⁅Z,⁅x.J-1,B-Φ⁆*x.Jᴴ⁆ := by
    have f₁ : x.J*⁅x.Jᴴ*Z*x.J,B⁆*x.Jᴴ = (x.J*x.Jᴴ)*Z*(x.J*B*x.Jᴴ)-(x.J*B*x.Jᴴ)*Z*(x.J*x.Jᴴ) := by
      rw [Ring.lie_def]
      noncomm_ring
    have f₂ : ⁅x.J,Φ⁆*x.Jᴴ+⁅x.J-1,B-Φ⁆*x.Jᴴ = x.J*B*x.Jᴴ-B*(x.J*x.Jᴴ) := by
      rw [Ring.lie_def,Ring.lie_def]
      noncomm_ring
    rw [sub_sub,← lie_add,f₂,f₁,x.unit.1,Ring.lie_def,Ring.lie_def]
    noncomm_ring
  have k₀ (X : PairM x.α (ω₁ × ω₂)) : normalizedHS (X*x.Jᴴ) ≤ normalizedHS X :=
    (hs_mul_right _ _).trans (mul_le_of_le_one_right (normalizedHS_nonneg _) hj.2)
  have k₁ (X : PairM x.α (ω₁ × ω₂)) : normalizedHS ⁅Z,X*x.Jᴴ⁆ ≤ 2*normalizedHS X := by
    have := normalizedHS_nonneg (X*x.Jᴴ)
    have := k₀ X
    refine (lie_size _ _).trans ?_
    calc 2*‖Z‖*normalizedHS (X*x.Jᴴ) ≤ 2*1*normalizedHS X := by gcongr
      _ = _ := by ring
  have g₁ : normalizedHS (x.J*⁅x.Jᴴ*Z*x.J,B⁆*x.Jᴴ) ≤ 2*normalizedHS (B-D) := by
    have := normalizedHS_nonneg (B-D)
    refine (k₀ _).trans ((hs_mul_left _ _).trans
      ((mul_le_of_le_one_left (normalizedHS_nonneg _) hj.1).trans ((x.turn_lie hZ).trans ?_)))
    calc 2*‖Z‖*normalizedHS (B-D) ≤ 2*1*normalizedHS (B-D) := by gcongr
      _ = _ := by ring
  have g₃ := (k₁ ⁅x.J-1,B-Φ⁆).trans (mul_le_mul_of_nonneg_left (lie_size (x.J-1) (B-Φ)) zero_le_two)
  rw [e₁]
  refine (hs_sub _ _).trans ((add_le_add ((hs_sub _ _).trans (add_le_add g₁ (k₁ _))) g₃).trans_eq ?_)
  ring

/-- The commutator of the register part with a transported operator of the second part. -/
theorem second_lie (x : Frame W₁ W₂ W K h C) {Y : PairM x.α ω₂} {B D : PairM x.α (ω₁ × ω₂)} (F : Mat x.α)
    (hZ : Commute D (x.Jᴴ*amplify x.α (siteStar ω₁ ω₂) Y*x.J)) :
    normalizedHS ⁅Y,auxHom x.α ω₂ F⁆ ≤ 2*‖Y‖*(normalizedHS (B-D)+normalizedHS (B-auxHom x.α (ω₁ × ω₂) F)+
      normalizedHS ⁅x.J,auxHom x.α (ω₁ × ω₂) F⁆) := by
  let Z := amplify x.α (siteStar ω₁ ω₂) Y
  let Φ := auxHom x.α (ω₁ × ω₂) F
  have hn : ‖Z‖ ≤ ‖Y‖ := NonUnitalStarAlgHom.norm_apply_le (amplify x.α (siteStar ω₁ ω₂)) Y
  have e₁ : normalizedHS ⁅Y,auxHom x.α ω₂ F⁆ = normalizedHS ⁅Z,Φ⁆ := by
    have k₁ : amplify x.α (siteStar ω₁ ω₂) (auxHom x.α ω₂ F) = Φ := amplify_first _ _ _
    have k₂ : ⁅Z,Φ⁆ = amplify x.α (siteStar ω₁ ω₂) ⁅Y,auxHom x.α ω₂ F⁆ := by
      rw [Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul,k₁]
    rw [k₂]
    exact (normalizedHS_hom _ _).symm
  have e₂ : normalizedHS ⁅x.Jᴴ*Z*x.J,Φ⁆ ≤ 2*‖Z‖*normalizedHS (B-D)+2*‖Z‖*normalizedHS (B-Φ) := by
    have k₁ : ⁅x.Jᴴ*Z*x.J,Φ⁆ = ⁅x.Jᴴ*Z*x.J,B⁆-⁅x.Jᴴ*Z*x.J,B-Φ⁆ := by rw [lie_sub,sub_sub_cancel]
    have := x.norm_turn Z
    have := normalizedHS_nonneg (B-Φ)
    rw [k₁]
    exact (hs_sub _ _).trans (add_le_add (x.turn_lie hZ) ((lie_size _ _).trans (by gcongr)))
  have k₁ := normalizedHS_nonneg (B-D)
  have k₂ := normalizedHS_nonneg (B-Φ)
  have k₃ := normalizedHS_nonneg ⁅x.J,Φ⁆
  rw [e₁]
  refine (lie_join W₁ W₂ W K h C x Z F).trans ((add_le_add e₂ le_rfl).trans ?_)
  calc _ = 2*‖Z‖*(normalizedHS (B-D)+normalizedHS (B-Φ)+normalizedHS ⁅x.J,Φ⁆) := by ring
    _ ≤ _ := by gcongr

/-- The distance of B from its register part. -/
theorem part_lie (x : Frame W₁ W₂ W K h C) {B D : PairM x.α (ω₁ × ω₂)}
    (hB : ∀ a : Mat ω₂, Commute B (siteHom x.α (ω₁ × ω₂) (siteHom ω₁ ω₂ a)))
    (hD : ∀ a : Mat ω₁, Commute D (x.Jᴴ*siteHom x.α (ω₁ × ω₂) (auxHom ω₁ ω₂ a)*x.J)) :
    normalizedHS (B-auxHom x.α (ω₁ × ω₂) (registerPart B)) ≤ Fintype.card (ω₁ × ω₂)*
      (2*normalizedHS (B-D)+2*normalizedHS ⁅x.J,auxHom x.α (ω₁ × ω₂) (registerPart B)⁆+
        4*‖x.J-1‖*normalizedHS (B-auxHom x.α (ω₁ × ω₂) (registerPart B))) := by
  refine registerPart_near B fun i j => ?_
  let X := siteHom x.α (ω₁ × ω₂) (auxHom ω₁ ω₂ (single i.1 j.1 1))
  let Y := siteHom x.α (ω₁ × ω₂) (siteHom ω₁ ω₂ (single i.2 j.2 1))
  have e₁ : siteHom x.α (ω₁ × ω₂) (single i j 1) = X*Y := by
    simp only [X,Y]
    rw [← map_mul]
    congr 1
    ext k l
    rw [auxHom_apply,siteHom_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,kronecker_apply]
    simp only [Matrix.single_apply,Prod.ext_iff]
    split_ifs <;> simp_all
  have e₂ : ⁅X*Y,B⁆ = ⁅X,B⁆*Y := by
    have := (hB (single i.2 j.2 1)).eq
    rw [Ring.lie_def,Ring.lie_def,Matrix.sub_mul,Matrix.mul_assoc X Y B,← this]
    noncomm_ring
  have e₃ : ‖Y‖ ≤ 1 := (norm_siteHom _ _).trans ((norm_siteHom _ _).trans (norm_unit _ _))
  have e₄ : ‖X‖ ≤ 1 := (norm_siteHom _ _).trans
    ((NonUnitalStarAlgHom.norm_apply_le (auxStar ω₁ ω₂) _).trans (norm_unit _ _))
  rw [e₁,e₂]
  refine (hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) e₃).trans ?_)
  exact x.first_lie (hD _) (aux_site_comm _ _).symm e₄

end Frame
end StringAtlas
end Kpz.Yangian.Corrected
