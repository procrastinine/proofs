import Kpz.YangianCorrected.CutComparison
import Kpz.ThermalCorrected.TwoSides
import Kpz.ThermalRegister.CutMetric

/-!
# The two projections of a local operator at a cut

The reference state at a cut is a product of the normalized trace on the
registers and a window, and of Gibbs states on the two far parts of the
chain. Consider the projections of an operator Y on the past and on the
future of the cut. If both are small, and if Y almost commutes with the
rotor, then their difference splits into two small parts. The first part is
orthogonal to a later future, and the second one is orthogonal to the past.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace
namespace Kpz.ThermalCorrected
open Fundamental Symmetric Strings StringAtlas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Nonempty ω₁] [Fintype ω₂] [DecidableEq ω₂] [Nonempty ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K : ℝ} {h : ℕ} {C : ℝ}

/-- A projection that preserves a Gibbs state and is a contraction in both norms. -/
structure Mean {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ)
    (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop where
  contraction : ∀ X, ‖E X‖ ≤ ‖X‖
  size : ∀ X, thermalNorm H β (E X) ≤ thermalNorm H β X
  idempotent : ∀ X, E (E X) = E X
  symmetric : ∀ X Y, gibbs H β ((E X)ᴴ*Y) = gibbs H β (Xᴴ*E Y)

/-- The remainder of a projection is not larger than the operator. -/
theorem Mean.remainder {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ}
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : Mean H β E) (hH : Hᴴ = H) (X : Matrix ι ι ℂ) :
    thermalNorm H β (X-E X) ≤ thermalNorm H β X := by
  refine Real.sqrt_le_sqrt ?_
  have h₁ : gibbs H β ((E X)ᴴ*E X) = gibbs H β (Xᴴ*E X) := by rw [h.symmetric,h.idempotent]
  have h₂ : gibbs H β ((E X)ᴴ*X) = gibbs H β (Xᴴ*E X) := h.symmetric X X
  have h₃ : gibbs H β ((X-E X)ᴴ*(X-E X)) = gibbs H β (Xᴴ*X)-gibbs H β ((E X)ᴴ*E X) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,gibbs_sub,gibbs_sub,gibbs_sub,h₁,h₂]
    ring
  rw [h₃,Complex.sub_re]
  linarith [ThermalState.gibbs_nonneg H (E X) β hH]

/-- The conditional expectations of the reference state at a cut. The map `left` averages over the far left part. The map `far`
is the projection on the future of a later cut. -/
structure Sides (x : Frame W₁ W₂ W K h C) (p : Sensor S₁ S₂) {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ) where
  herm : Hᴴ = H
  embed : PairM x.α (ω₁ × ω₂) →⋆ₐ[ℂ] Matrix ι ι ℂ
  central : ∀ X, Commute H (embed X)
  mean : Matrix ι ι ℂ →ₗ[ℂ] PairM x.α (ω₁ × ω₂)
  mean_left : ∀ X Y, mean (embed X*Y) = X*mean Y
  mean_right : ∀ X Y, mean (Y*embed X) = mean Y*X
  mean_one : mean 1 = 1
  mean_state : ∀ Y, ntr (mean Y) = gibbs H β Y
  left : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ
  left_size : ∀ Y, thermalNorm H β (left Y) ≤ thermalNorm H β Y
  past : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ
  isPast : Mean H β past
  future : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ
  isFuture : Mean H β future
  far : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ
  isFar : Mean H β far
  past_register : ∀ F, past (embed (auxHom x.α (ω₁ × ω₂) F)) = embed (auxHom x.α (ω₁ × ω₂) F)
  future_register : ∀ F, future (embed (x.Jᴴ*auxHom x.α (ω₁ × ω₂) F*x.J)) = embed (x.Jᴴ*auxHom x.α (ω₁ × ω₂) F*x.J)
  past_left : ∀ B, past B = B → left B = embed (mean B)
  past_mean : ∀ B, past B = B → ∀ a : Mat ω₂, Commute (mean B) (siteHom x.α (ω₁ × ω₂) (siteHom ω₁ ω₂ a))
  far_left : ∀ D, far D = D → left D = D
  far_mean : ∀ D, far D = D → ∀ a : Mat ω₁, Commute (mean D) (x.Jᴴ*siteHom x.α (ω₁ × ω₂) (auxHom ω₁ ω₂ a)*x.J)
  far_pointer : ∀ D, far D = D → ∀ i,
    Commute (mean D) (x.Jᴴ*amplify x.α (siteStar ω₁ ω₂) (x.Rᴴ*siteHom x.α ω₂ (p.D i)*x.R)*x.J) ∧
    Commute (mean D) (x.Jᴴ*amplify x.α (siteStar ω₁ ω₂) (x.Rᴴ*siteHom x.α ω₂ (p.D i)ᴴ*x.R)*x.J)

theorem hs_opposite {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι ℂ) : normalizedHS (-X) = normalizedHS X := by
  rw [← neg_one_smul ℂ X,hs_smul,norm_neg,norm_one,one_mul]

theorem thermalNorm_sub {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} (hH : Hᴴ = H)
    (X Y : Matrix ι ι ℂ) : thermalNorm H β (X-Y) ≤ thermalNorm H β X+thermalNorm H β Y := by
  have h₁ : X-Y = X+(-1:ℂ)•Y := by rw [neg_one_smul,sub_eq_add_neg]
  have h₂ := thermalNorm_smul H β Y hH (-1:ℂ)
  rw [norm_neg,norm_one,one_mul] at h₂
  rw [h₁,← h₂]
  exact thermalNorm_add H β X _ hH

namespace Sides
variable {x : Frame W₁ W₂ W K h C} {p : Sensor S₁ S₂} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ}
  (S : Sides x p H β)

omit [Nonempty ω₁] [Nonempty ω₂] [Nonempty ι] in
theorem embed_size (X : PairM x.α (ω₁ × ω₂)) : thermalNorm H β (S.embed X) = normalizedHS X := by
  have h₁ : gibbs H β ((S.embed X)ᴴ*S.embed X) = ntr (Xᴴ*X) := by
    rw [← S.mean_state,← Matrix.mul_one ((S.embed X)ᴴ*S.embed X),Matrix.mul_assoc]
    have h₂ : (S.embed X)ᴴ = S.embed Xᴴ := (map_star S.embed X).symm
    rw [h₂,S.mean_left,S.mean_left,S.mean_one,Matrix.mul_one]
  have h₂ : 0 ≤ normalizedHS X := normalizedHS_nonneg _
  rw [thermalNorm,h₁,← Real.sqrt_sq h₂,normalizedHS_sq]
  rfl

omit [Nonempty ω₁] [Nonempty ω₂] in
theorem mean_size (Y : Matrix ι ι ℂ) : normalizedHS (S.mean Y) ≤ thermalNorm H β Y := by
  let X := S.embed (S.mean Y)
  have h₁ : normalizedHS (S.mean Y)^2 = (gibbs H β (Xᴴ*Y)).re := by
    have h₂ : Xᴴ = S.embed (S.mean Y)ᴴ := (map_star S.embed (S.mean Y)).symm
    rw [h₂,← S.mean_state,S.mean_left,normalizedHS_sq]
    rfl
  have h₂ : normalizedHS (S.mean Y)^2 ≤ normalizedHS (S.mean Y)*thermalNorm H β Y := by
    rw [h₁,← S.embed_size (S.mean Y)]
    exact (Complex.re_le_norm _).trans (thermalNorm_pair H β X Y S.herm)
  rcases (normalizedHS_nonneg (S.mean Y)).eq_or_lt with h|h
  · rw [← h]
    exact thermalNorm_nonneg _ _ _
  · rw [sq] at h₂
    exact le_of_mul_le_mul_left h₂ h

theorem register_size (X : PairM x.α (ω₁ × ω₂)) (Y : Matrix ι ι ℂ) :
    thermalNorm H β (S.embed X*Y) ≤ ‖X‖*thermalNorm H β Y ∧ thermalNorm H β (Y*S.embed X) ≤ ‖X‖*thermalNorm H β Y := by
  have hn : ‖S.embed X‖ ≤ ‖X‖ := NonUnitalStarAlgHom.norm_apply_le S.embed X
  have h₁ := thermalNorm_left H β (S.embed X) Y S.herm
  have h₂ := thermalNorm_right H β Y (S.embed X) S.herm
  rw [imaginary_of_commute _ _ _ (S.central X)] at h₂
  have h₃ := thermalNorm_nonneg H β Y
  exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

theorem lie_register (X : PairM x.α (ω₁ × ω₂)) (Y : Matrix ι ι ℂ) :
    thermalNorm H β ⁅S.embed X,Y⁆ ≤ 2*‖X‖*thermalNorm H β Y := by
  have h₁ := S.register_size X Y
  rw [Ring.lie_def]
  exact (thermalNorm_sub S.herm _ _).trans ((add_le_add h₁.1 h₁.2).trans_eq (by ring))

omit [Nonempty ω₁] [Nonempty ω₂] [Nonempty ι] in
theorem mean_lie (X : PairM x.α (ω₁ × ω₂)) (Y : Matrix ι ι ℂ) : S.mean ⁅S.embed X,Y⁆ = ⁅X,S.mean Y⁆ := by
  rw [Ring.lie_def,Ring.lie_def,map_sub,S.mean_left,S.mean_right]

/-- An operator of the past that is close to a later future is close to an operator on the registers. -/
theorem past_near {c : ℝ} (hc : 0 < c) (hR : ∀ B D : PairM x.α (ω₁ × ω₂),
      (∀ a : Mat ω₂, Commute B (siteHom x.α (ω₁ × ω₂) (siteHom ω₁ ω₂ a))) →
      (∀ a : Mat ω₁, Commute D (x.Jᴴ*siteHom x.α (ω₁ × ω₂) (auxHom ω₁ ω₂ a)*x.J)) →
      (∀ i, Commute D (x.Jᴴ*amplify x.α (siteStar ω₁ ω₂) (x.Rᴴ*siteHom x.α ω₂ (p.D i)*x.R)*x.J)) →
      normalizedHS (B-auxHom x.α (ω₁ × ω₂) (registerPart B)) ≤ c*(normalizedHS (B-D)+x.δ^h*normalizedHS B) ∧
      x.cost p (registerPart B) ≤ c*(normalizedHS (B-D)+x.δ^h*normalizedHS B))
    {B : Matrix ι ι ℂ} (hB : S.past B = B) :
    let N := thermalNorm H β (B-S.far B)+x.δ^h*thermalNorm H β B
    let F := registerPart (S.mean B)
    thermalNorm H β (B-S.embed (auxHom x.α (ω₁ × ω₂) F)) ≤ (2+c)*N ∧ x.cost p Fᴴ ≤ c*N := by
  intro N F
  let D := S.far B
  have hD : S.far D = D := S.isFar.idempotent B
  have hδ := pow_nonneg x.pos.le h
  have hd : normalizedHS (S.mean B-S.mean D) ≤ thermalNorm H β (B-D) := by
    rw [← map_sub]
    exact S.mean_size _
  have hN : normalizedHS (S.mean B-S.mean D)+x.δ^h*normalizedHS (S.mean B) ≤ N :=
    add_le_add hd (mul_le_mul_of_nonneg_left (S.mean_size B) hδ)
  have h₁ := hR (S.mean B) (S.mean D) (S.past_mean B hB) (S.far_mean D hD) fun i => (S.far_pointer D hD i).1
  constructor
  · have h₂ : B-S.embed (auxHom x.α (ω₁ × ω₂) F) = ((B-D)-S.left (B-D))+S.embed (S.mean B-auxHom x.α (ω₁ × ω₂) F) := by
      rw [map_sub,S.past_left B hB,S.far_left D hD,map_sub]
      abel
    have h₃ := thermalNorm_nonneg H β (B-D)
    have h₄ : thermalNorm H β (B-D) ≤ N := le_add_of_nonneg_right (mul_nonneg hδ (thermalNorm_nonneg _ _ _))
    rw [h₂]
    refine (thermalNorm_add H β _ _ S.herm).trans ?_
    rw [S.embed_size]
    have h₅ := (thermalNorm_sub S.herm (B-D) (S.left (B-D))).trans (add_le_add le_rfl (S.left_size (B-D)))
    have h₆ := h₁.1.trans (mul_le_mul_of_nonneg_left hN hc.le)
    linarith
  · have hs {X Y : PairM x.α (ω₁ × ω₂)} (hX : Commute X Yᴴ) : Commute Xᴴ Y := by
      have := congrArg conjTranspose hX.eq
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at this
      exact this.symm
    have hm (Y : PairM x.α (ω₁ × ω₂)) : (x.Jᴴ*Y*x.J)ᴴ = x.Jᴴ*Yᴴ*x.J := by
      rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    have hsite {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] (a : Mat ν) :
        (siteHom κ ν a)ᴴ = siteHom κ ν aᴴ := (map_star (siteStar κ ν) a).symm
    have haux {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] (a : Mat κ) :
        (auxHom κ ν a)ᴴ = auxHom κ ν aᴴ := (map_star (auxStar κ ν) a).symm
    have h₂ := hR (S.mean B)ᴴ (S.mean D)ᴴ
      (fun a => hs (by rw [hsite,hsite]; exact S.past_mean B hB aᴴ))
      (fun a => hs (by rw [hm,hsite,haux]; exact S.far_mean D hD aᴴ))
      (fun i => hs (by
        have h₃ := (S.far_pointer D hD i).2
        have h₄ : (amplify x.α (siteStar ω₁ ω₂) (x.Rᴴ*siteHom x.α ω₂ (p.D i)*x.R))ᴴ =
            amplify x.α (siteStar ω₁ ω₂) (x.Rᴴ*siteHom x.α ω₂ (p.D i)ᴴ*x.R) := by
          rw [← hsite]
          refine (map_star (amplify x.α (siteStar ω₁ ω₂)) _).symm.trans (congrArg _ ?_)
          rw [star_eq_conjTranspose,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
        rw [hm,h₄]
        exact h₃))
    rw [← conjTranspose_sub,hs_adjoint,hs_adjoint,registerPart_star] at h₂
    exact h₂.2.trans (mul_le_mul_of_nonneg_left hN hc.le)

/-- The commutators of an operator with the entries of the rotor. -/
def turning (Y : Matrix ι ι ℂ) : ℝ :=
  ∑ k, ∑ l, thermalNorm H β ⁅S.embed (auxHom x.α (ω₁ × ω₂) (x.G.at' 0 k l)),Y⁆

omit [Nonempty ω₁] [Nonempty ω₂] [Nonempty ι] in
theorem turning_nonneg (Y : Matrix ι ι ℂ) : 0 ≤ S.turning Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => thermalNorm_nonneg _ _ _

/-- The local part of a small operator that almost commutes with the rotor is a regular test. -/
theorem mean_test {Y Z : Matrix ι ι ℂ} {a e μ : ℝ} (hY : thermalNorm H β Y ≤ μ) (hZ : thermalNorm H β Z ≤ e)
    (ha : S.turning Y ≤ a) (F : Mat x.α) (i j : ω₁ × ω₂) :
    (x.probe F).Test true (blocks (S.mean (Y-Z)) i j)
      (Real.sqrt (Fintype.card (ω₁ × ω₂))*(μ+e+(a+8*e)/x.δ)) := by
  let n := Real.sqrt (Fintype.card (ω₁ × ω₂))
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hμ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hY
  have he : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans hZ
  have ha₀ : 0 ≤ a := (S.turning_nonneg Y).trans ha
  have hδ := x.pos
  apply Probe.Test.of_drift
  · refine (blocks_hs _ i j).trans (mul_le_mul_of_nonneg_left ?_ hn)
    refine (S.mean_size _).trans ((thermalNorm_sub S.herm Y Z).trans ?_)
    have : 0 ≤ (a+8*e)/x.δ := by positivity
    linarith
  · have h₁ (k l : Fin 2) : normalizedHS ⁅x.G.at' 0 k l,blocks (S.mean (Y-Z)) i j⁆ ≤
        n*(thermalNorm H β ⁅S.embed (auxHom x.α (ω₁ × ω₂) (x.G.at' 0 k l)),Y⁆+2*e) := by
      let A := auxHom x.α (ω₁ × ω₂) (x.G.at' 0 k l)
      have hA : ‖A‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le (auxStar x.α (ω₁ × ω₂)) _).trans
        ((norm_entry k l (flatten (x.G.at' 0))).trans (by simpa using x.G.at_norm x.pos.le 0))
      have k₁ : ⁅x.G.at' 0 k l,blocks (S.mean (Y-Z)) i j⁆ = -blocks ⁅S.mean (Y-Z),A⁆ i j := by
        rw [blocks_lie,lie_skew]
      have k₂ : -⁅S.mean (Y-Z),A⁆ = S.mean ⁅S.embed A,Y-Z⁆ := by rw [lie_skew,S.mean_lie]
      have k₃ : normalizedHS ⁅S.mean (Y-Z),A⁆ ≤ thermalNorm H β ⁅S.embed A,Y⁆+2*e := by
        rw [← hs_opposite,k₂]
        refine (S.mean_size _).trans ?_
        rw [lie_sub]
        refine (thermalNorm_sub S.herm _ _).trans (add_le_add le_rfl ((S.lie_register A Z).trans ?_))
        have := thermalNorm_nonneg H β Z
        calc 2*‖A‖*thermalNorm H β Z ≤ 2*1*e := by gcongr
          _ = 2*e := by ring
      rw [k₁,hs_opposite]
      exact (blocks_hs _ i j).trans (mul_le_mul_of_nonneg_left k₃ hn)
    have h₂ : Rotor.drift (blocks (S.mean (Y-Z)) i j) (x.G.at' 0) ≤ n*(a+8*e) := by
      refine (drift_sum _ _).trans ((Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h₁ k l).trans ?_)
      simp only [← Finset.mul_sum,Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (add_le_add ha ?_) hn
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      linarith
    refine h₂.trans ?_
    change n*(a+8*e) ≤ x.δ*(n*(μ+e+(a+8*e)/x.δ))
    have h₃ : x.δ*(n*(μ+e+(a+8*e)/x.δ)) = n*(x.δ*(μ+e))+n*(a+8*e) := by field_simp
    rw [h₃]
    have : 0 ≤ n*(x.δ*(μ+e)) := by positivity
    linarith

omit [Nonempty ω₁] [Nonempty ω₂] [Nonempty ι] in
/-- The pairing of the difference of the two projections with an operator of the past. The register part of this operator is
replaced by its difference from its conjugate by the join. -/
theorem past_pairing (Y : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} (hB : S.past B = B) (F : Mat x.α) :
    gibbs H β (Bᴴ*(S.past Y-S.future Y)) =
      gibbs H β ((B-S.embed (auxHom x.α (ω₁ × ω₂) F))ᴴ*(S.past Y-S.past (S.future Y)))+
        ntr ((auxHom x.α (ω₁ × ω₂) Fᴴ-x.Jᴴ*auxHom x.α (ω₁ × ω₂) Fᴴ*x.J)*S.mean (Y-S.future Y)) := by
  let Φ := auxHom x.α (ω₁ × ω₂) F
  let T := Y-S.future Y
  have hstar (X : PairM x.α (ω₁ × ω₂)) : (S.embed X)ᴴ = S.embed Xᴴ := (map_star S.embed X).symm
  have e₁ : gibbs H β (Bᴴ*(S.past Y-S.future Y)) = gibbs H β (Bᴴ*T) := by
    rw [Matrix.mul_sub,Matrix.mul_sub,gibbs_sub,gibbs_sub,← S.isPast.symmetric,hB]
  have k₁ : gibbs H β ((S.embed (x.Jᴴ*Φ*x.J))ᴴ*T) = 0 := by
    have k₂ : S.future T = 0 := by rw [map_sub,S.isFuture.idempotent,sub_self]
    rw [← S.future_register F,S.isFuture.symmetric,k₂,Matrix.mul_zero,gibbs_zero_matrix]
  have k₂ : gibbs H β ((S.embed Φ)ᴴ*T) = ntr ((auxHom x.α (ω₁ × ω₂) Fᴴ-x.Jᴴ*auxHom x.α (ω₁ × ω₂) Fᴴ*x.J)*S.mean T) := by
    have k₃ : (Φ-x.Jᴴ*Φ*x.J)ᴴ = auxHom x.α (ω₁ × ω₂) Fᴴ-x.Jᴴ*auxHom x.α (ω₁ × ω₂) Fᴴ*x.J := by
      have k₄ : Φᴴ = auxHom x.α (ω₁ × ω₂) Fᴴ := (map_star (auxStar x.α (ω₁ × ω₂)) F).symm
      rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,k₄,Matrix.mul_assoc]
    have k₄ : gibbs H β ((S.embed Φ)ᴴ*T) = gibbs H β ((S.embed (Φ-x.Jᴴ*Φ*x.J))ᴴ*T) := by
      rw [map_sub,conjTranspose_sub,Matrix.sub_mul,gibbs_sub,k₁,sub_zero]
    rw [k₄,hstar,← S.mean_state,S.mean_left,k₃]
  have k₃ : gibbs H β ((B-S.embed Φ)ᴴ*T) = gibbs H β ((B-S.embed Φ)ᴴ*(S.past Y-S.past (S.future Y))) := by
    have k₄ : S.past (B-S.embed Φ) = B-S.embed Φ := by rw [map_sub,hB,S.past_register]
    rw [← map_sub,← S.isPast.symmetric,k₄]
  rw [e₁,← k₂,← k₃,conjTranspose_sub,Matrix.sub_mul,gibbs_sub,sub_add_cancel]

end Sides

variable (W₁ W₂ W K h C) (p : Sensor S₁ S₂)

/-- The pairing of the difference of the two projections with an operator of the past is controlled by the distance of this
operator from a later future. -/
theorem past_claim (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ (x : Frame W₁ W₂ W K h C), c*Real.sqrt x.δ ≤ 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} (S : Sides x p H β) {Y : Matrix ι ι ℂ}
      {a e μ : ℝ}, thermalNorm H β Y ≤ μ → thermalNorm H β (S.past Y) ≤ e → thermalNorm H β (S.future Y) ≤ e → S.turning Y ≤ a →
        ∀ B, S.past B = B → ‖gibbs H β (Bᴴ*(S.past Y-S.future Y))‖ ≤
          c*(e+a+x.δ*μ)*(thermalNorm H β (B-S.far B)+x.δ^h*thermalNorm H β B) := by
  obtain ⟨c₀,hc₀,h₀⟩ := Frame.near_register W₁ W₂ W K h C p hC hK
  obtain ⟨c₁,hc₁,h₁⟩ := Frame.load_pairing W₁ W₂ W K h C p hC hK
  let n := Real.sqrt (Fintype.card (ω₁ × ω₂))
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  let c := c₀+2*(2+c₀)+9*c₁*c₀*n
  have hc : 0 < c := by positivity
  refine ⟨c,hc,fun x hx {ι} _ _ _ {H β} S {Y a e μ} hY hP hF hT B hB => ?_⟩
  have hδ := x.pos
  have hμ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hY
  have he : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans hP
  have ha : 0 ≤ a := (S.turning_nonneg Y).trans hT
  have hx₀ : c₀*Real.sqrt x.δ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hx
    have : 0 ≤ 2*(2+c₀)+9*c₁*c₀*n := by positivity
    simp only [c]
    linarith
  obtain ⟨hr,hl⟩ := S.past_near hc₀ (h₀ x hx₀) hB
  rw [S.past_pairing Y hB (registerPart (S.mean B))]
  generalize hN' : thermalNorm H β (B-S.far B)+x.δ^h*thermalNorm H β B = N at *
  have hN : 0 ≤ N := by
    rw [← hN']
    exact add_nonneg (thermalNorm_nonneg _ _ _) (mul_nonneg (pow_nonneg hδ.le _) (thermalNorm_nonneg _ _ _))
  generalize registerPart (S.mean B) = F at *
  have k₁ : ‖gibbs H β ((B-S.embed (auxHom x.α (ω₁ × ω₂) F))ᴴ*(S.past Y-S.past (S.future Y)))‖ ≤ (2+c₀)*N*(2*e) := by
    refine (thermalNorm_pair H β _ _ S.herm).trans (mul_le_mul hr ?_ (thermalNorm_nonneg _ _ _) (by positivity))
    refine (thermalNorm_sub S.herm _ _).trans ?_
    have := (S.isPast.size (S.future Y)).trans hF
    linarith
  have k₂ : ‖ntr ((auxHom x.α (ω₁ × ω₂) Fᴴ-x.Jᴴ*auxHom x.α (ω₁ × ω₂) Fᴴ*x.J)*S.mean (Y-S.future Y))‖ ≤
      9*c₁*c₀*n*(e+a+x.δ*μ)*N := by
    refine (h₁ x Fᴴ (S.mean (Y-S.future Y)) _ (S.mean_test hY hF hT Fᴴ)).trans ?_
    change c₁*x.δ*x.cost p Fᴴ*(n*(μ+e+(a+8*e)/x.δ)) ≤ _
    have k₅ : 0 ≤ μ+e+(a+8*e)/x.δ := by positivity
    have k₆ : c₁*x.δ*x.cost p Fᴴ ≤ c₁*x.δ*(c₀*N) := mul_le_mul_of_nonneg_left hl (by positivity)
    have k₇ : c₁*x.δ*(c₀*N)*(n*(μ+e+(a+8*e)/x.δ)) = c₁*c₀*n*N*(x.δ*μ+x.δ*e+a+8*e) := by field_simp; ring
    refine (mul_le_mul_of_nonneg_right k₆ (by positivity)).trans (k₇.trans_le ?_)
    have k₈ : x.δ*μ+x.δ*e+a+8*e ≤ 9*(e+a+x.δ*μ) := by
      have : x.δ*e ≤ e := mul_le_of_le_one_left he x.small
      have : 0 ≤ x.δ*μ := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_left k₈ (by positivity)).trans_eq ?_
    ring
  refine (norm_add_le _ _).trans ((add_le_add k₁ k₂).trans ?_)
  have k₃ : 0 ≤ x.δ*μ := by positivity
  have k₄ : (2+c₀)*N*(2*e) ≤ 2*(2+c₀)*(e+a+x.δ*μ)*N := by
    have k₅ : (2+c₀)*N*(2*e) = 2*(2+c₀)*e*N := by ring
    rw [k₅]
    gcongr
    linarith
  have k₅ : 0 ≤ c₀*(e+a+x.δ*μ)*N := by positivity
  simp only [c]
  linarith

/-- The Hilbert space of a Gibbs state. -/
def gibbsVector {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
  ((Real.sqrt (partition H β).re : ℝ) : ℂ)⁻¹•ThermalTransport.Weighted.rep H β

theorem gibbsVector_norm {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} (hH : Hᴴ = H)
    (X : Matrix ι ι ℂ) : ‖gibbsVector H β X‖ = thermalNorm H β X := by
  rw [thermalNorm_rep H β X hH,gibbsVector,LinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),inv_mul_eq_div]

theorem gibbsVector_inner {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} (hH : Hᴴ = H)
    (X Y : Matrix ι ι ℂ) : ⟪gibbsVector H β X,gibbsVector H β Y⟫_ℂ = gibbs H β (Xᴴ*Y) := by
  have hZ : 0 ≤ (partition H β).re := (partition_pos H β hH).le
  rw [gibbs_inner H X Y β hH,gibbsVector,LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,← mul_assoc,
    map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt hZ,inv_mul_eq_div]
  rfl

theorem Mean.sided {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} (hH : Hᴴ = H)
    {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h : Mean H β E) :
    SidedProjection (gibbsVector H β) (LinearMap.toContinuousLinearMap E) where
  contraction := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => by rw [one_mul]; exact h.contraction X
  idempotent := h.idempotent
  symmetric X Y := by
    rw [gibbsVector_inner hH,gibbsVector_inner hH]
    exact h.symmetric X Y

/-- The difference of the two projections is the sum of a part that is orthogonal to a later future and of a part that is
almost orthogonal to the past. -/
theorem cut_split (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ (x : Frame W₁ W₂ W K h C), c*Real.sqrt x.δ ≤ 1 →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} {β : ℝ} (S : Sides x p H β) {Y : Matrix ι ι ℂ}
      {a e μ z : ℝ}, thermalNorm H β Y ≤ μ → thermalNorm H β (S.past Y) ≤ e → thermalNorm H β (S.future Y) ≤ e → S.turning Y ≤ a →
        0 < z → 2*‖Y‖*x.δ^h ≤ z*(e+a+x.δ*μ) → ∃ y, S.far y = 0 ∧ ‖y‖ ≤ 4*‖Y‖/z ∧ thermalNorm H β y ≤ c*(e+a+x.δ*μ) ∧
          thermalNorm H β (S.past (S.past Y-S.future Y-y)) ≤ Real.sqrt z*(c*(e+a+x.δ*μ)) ∧
          ∀ V : Submodule ℂ (Matrix ι ι ℂ), (∀ X ∈ V, S.past X ∈ V) → (∀ X ∈ V, S.far X ∈ V) → S.past Y-S.future Y ∈ V → y ∈ V := by
  obtain ⟨c₀,hc₀,h₀⟩ := past_claim W₁ W₂ W K h C p hC hK
  let c := 2*c₀+2
  have hc : 0 < c := by positivity
  refine ⟨c,hc,fun x hx {ι} _ _ _ {H β} S {Y a e μ z} hY hP hF hT hz hs => ?_⟩
  have hδ := x.pos
  have hμ : 0 ≤ μ := (thermalNorm_nonneg _ _ _).trans hY
  have he : 0 ≤ e := (thermalNorm_nonneg _ _ _).trans hP
  have ha : 0 ≤ a := (S.turning_nonneg Y).trans hT
  let r := e+a+x.δ*μ
  have hr : 0 ≤ r := by positivity
  have hx₀ : c₀*Real.sqrt x.δ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hx
    simp only [c]
    linarith
  let v := S.past Y-S.future Y
  have hv : ‖v‖ ≤ 2*‖Y‖ := by
    refine (norm_sub_le _ _).trans ?_
    linarith [S.isPast.contraction Y,S.isFuture.contraction Y]
  obtain ⟨y,h₁,h₂,h₃,h₄,h₅⟩ := two_sides (S.isPast.sided S.herm) (S.isFar.sided S.herm) (v:=v) (a:=c₀*r) (κ:=c₀*r^2) hz
    (fun B hB hBn => by
      rw [gibbsVector_inner S.herm,gibbsVector_norm S.herm]
      refine (h₀ x hx₀ S hY hP hF hT B hB).trans ?_
      change c₀*r*(thermalNorm H β (B-S.far B)+x.δ^h*thermalNorm H β B) ≤ c₀*r*thermalNorm H β (B-S.far B)+c₀*r^2
      have k₁ : x.δ^h*thermalNorm H β B ≤ r := by
        have k₂ : thermalNorm H β B ≤ 2*‖Y‖/z := (thermalNorm_le H β B S.herm).trans (hBn.trans (by gcongr))
        refine (mul_le_mul_of_nonneg_left k₂ (pow_nonneg hδ.le _)).trans ?_
        rw [mul_div_assoc',div_le_iff₀ hz]
        linarith
      have k₂ := mul_le_mul_of_nonneg_left k₁ (mul_nonneg hc₀.le hr)
      linarith)
  rw [gibbsVector_norm S.herm] at h₃ h₄
  have hcr : 0 ≤ c*r := mul_nonneg hc.le hr
  refine ⟨y,h₁,?_,?_,?_,fun V hp hf hv => h₅ V V.closed_of_finiteDimensional hp hf hv⟩
  · refine h₂.trans ?_
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hz.le
  · refine le_of_sq_le_sq (h₃.trans ?_) hcr
    simp only [c]
    nlinarith [sq_nonneg r,mul_nonneg hc₀.le (sq_nonneg r),mul_nonneg (sq_nonneg c₀) (sq_nonneg r)]
  · refine le_of_sq_le_sq (h₄.trans ?_) (mul_nonneg (Real.sqrt_nonneg _) hcr)
    rw [mul_pow (Real.sqrt z),Real.sq_sqrt hz.le]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    simp only [c]
    nlinarith [sq_nonneg r,mul_nonneg hc₀.le (sq_nonneg r),mul_nonneg (sq_nonneg c₀) (sq_nonneg r)]

end Kpz.ThermalCorrected
