import Kpz.YangianCorrected.SensorSmall

/-!
# Comparing the past and future at a cut

The difference of two nearby operators bounds the commutators of
their register part with the measured rotations. The terms from the
join may then be absorbed regardless of the parity of the spins.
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

namespace StringAtlas
open Probe
variable {ω₁ ω₂ : Type} [Fintype ω₁] [DecidableEq ω₁] [Nonempty ω₁] [Fintype ω₂] [DecidableEq ω₂] [Nonempty ω₂]
  {S₁ J₁ : Triple (Mat ω₁)} {S₂ J₂ : Triple (Mat ω₂)} {J₀ : Triple (Mat (ω₁ × ω₂))}

namespace Frame
variable {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀}
  {K : ℝ} {h : ℕ} {C : ℝ} (x : Frame W₁ W₂ W K h C)


variable (W₁ W₂ W K h C) (p : Sensor S₁ S₂)

/-- The change of an operator on the registers under conjugation by the join. -/
theorem join_shift (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Frame W₁ W₂ W K h C),
    ‖x.J-1‖ ≤ c*Real.sqrt x.δ ∧ ∀ F : Mat x.α, normalizedHS ⁅x.J,auxHom x.α (ω₁ × ω₂) F⁆ ≤ c*Real.sqrt x.δ*x.cost p F := by
  obtain ⟨c,hc,hs⟩ := sensor_small W₁ W₂ W K h C p hC hK
  let n : ℝ := Fintype.card (ω₁ × ω₂)
  refine ⟨n*(n*c),by positivity,fun x => ⟨?_,fun F => ?_⟩⟩
  · refine (norm_blocks _).trans ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (hs x 0 i j).2.norm).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change n*(n*(c*Real.sqrt x.δ)) = _
    ring
  · have h₁ : ⁅x.J,auxHom x.α (ω₁ × ω₂) F⁆ = ⁅x.J-1,auxHom x.α (ω₁ × ω₂) F⁆ := by
      rw [Ring.lie_def,Ring.lie_def]
      noncomm_ring
    rw [h₁]
    refine (hs_blocks _).trans ((Finset.sum_le_sum (g:=fun _ => ∑ _j : ω₁ × ω₂, c*Real.sqrt x.δ*x.cost p F)
      fun i _ => Finset.sum_le_sum fun j _ => ?_).trans_eq ?_)
    · rw [blocks_lie]
      exact (hs x F i j).2.lie_norm
    · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change n*(n*(c*Real.sqrt x.δ*x.cost p F)) = _
      ring

/-- An operator on the registers and its conjugate by the join are close in a pairing with a regular test. -/
theorem load_pairing (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Frame W₁ W₂ W K h C) (F : Mat x.α)
    (Q : PairM x.α (ω₁ × ω₂)) (q : ℝ), (∀ i j, (x.probe F).Test true (blocks Q i j) q) →
      ‖ntr ((auxHom x.α (ω₁ × ω₂) F-x.Jᴴ*auxHom x.α (ω₁ × ω₂) F*x.J)*Q)‖ ≤ c*x.δ*x.cost p F*q := by
  obtain ⟨c,hc,hs⟩ := sensor_small W₁ W₂ W K h C p hC hK
  let n : ℝ := Fintype.card (ω₁ × ω₂)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨n*(c*(5*c*n)),by positivity,fun x F Q q hQ => ?_⟩
  let Φ := auxHom x.α (ω₁ × ω₂) F
  have hx : Φ-x.Jᴴ*Φ*x.J = x.Jᴴ*⁅x.J-1,Φ⁆ := by
    have : ⁅x.J-1,Φ⁆ = x.J*Φ-Φ*x.J := by rw [Ring.lie_def]; noncomm_ring
    rw [this,Matrix.mul_sub,← Matrix.mul_assoc,x.unit.2,Matrix.one_mul,Matrix.mul_assoc]
  have ht (i j) : (x.probe F).Test true (blocks (Q*x.Jᴴ) i j) (5*c*n*q) := by
    let f (z : ω₁ × ω₂) : Mat x.α := blocks Q i z*blocks x.Jᴴ z j
    have hb : blocks (Q*x.Jᴴ) i j = ∑ z, f z := by rw [map_mul,Matrix.mul_apply]
    have h₂ (s : Finset (ω₁ × ω₂)) : (x.probe F).Test true (∑ z ∈ s, f z : Mat x.α) (s.card*(5*c*q)) := by
      classical
      induction s using Finset.induction_on with
      | empty => exact (Test.zero (x:=x.probe F) (b:=true)).mono (by simp)
      | insert z s hz ih =>
        have h₃ : (x.probe F).Test true (f z+∑ z ∈ s, f z : Mat x.α) ((insert z s).card*(5*c*q)) := by
          rw [Finset.card_insert_of_notMem hz]
          refine (((hQ i z).mul_right (hs x F z j).1).add ih).mono ?_
          push_cast
          linarith
        exact (congrArg (fun M : Mat x.α => (x.probe F).Test true M ((insert z s).card*(5*c*q))) (Finset.sum_insert hz)).mpr h₃
    refine (congrArg (fun M : Mat x.α => (x.probe F).Test true M (5*c*n*q)) hb).mpr ((h₂ univ).mono (le_of_eq ?_))
    rw [Finset.card_univ]
    change n*(5*c*q) = _
    ring
  have h₂ : ntr ((Φ-x.Jᴴ*Φ*x.J)*Q) = (Fintype.card (ω₁ × ω₂):ℂ)⁻¹*∑ i, ∑ j,
      ntr (⁅blocks (x.J-1) i j,F⁆*blocks (Q*x.Jᴴ) j i) := by
    rw [hx,Matrix.mul_assoc,ntr_mul_comm,Matrix.mul_assoc,blocks_pairing]
    simp only [Φ,blocks_lie]
  change ‖ntr ((Φ-x.Jᴴ*Φ*x.J)*Q)‖ ≤ _
  rw [h₂,norm_mul,norm_inv,Complex.norm_natCast]
  have h₃ : ‖∑ i, ∑ j, ntr (⁅blocks (x.J-1) i j,F⁆*blocks (Q*x.Jᴴ) j i)‖ ≤
      n*(n*(c*x.δ*x.cost p F*(5*c*n*q))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => (hs x F i j).2.pairing _ _ (ht j i))).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rfl
  calc n⁻¹*‖_‖ ≤ n⁻¹*(n*(n*(c*x.δ*x.cost p F*(5*c*n*q)))) := by gcongr
    _ = _ := by
        rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
        ring

/-- An operator from the past that is close to the future is close to an operator on the registers, and this
operator almost commutes with the rotor. -/
theorem near_register (hC : 0 ≤ C) (hK : 0 ≤ K) : ∃ c : ℝ, 0 < c ∧ ∀ (x : Frame W₁ W₂ W K h C),
    c*Real.sqrt x.δ ≤ 1 → ∀ B D : PairM x.α (ω₁ × ω₂),
      (∀ a : Mat ω₂, Commute B (siteHom x.α (ω₁ × ω₂) (siteHom ω₁ ω₂ a))) →
      (∀ a : Mat ω₁, Commute D (x.Jᴴ*siteHom x.α (ω₁ × ω₂) (auxHom ω₁ ω₂ a)*x.J)) →
      (∀ i, Commute D (x.Jᴴ*amplify x.α (siteStar ω₁ ω₂) (x.Rᴴ*siteHom x.α ω₂ (p.D i)*x.R)*x.J)) →
      normalizedHS (B-auxHom x.α (ω₁ × ω₂) (registerPart B)) ≤ c*(normalizedHS (B-D)+x.δ^h*normalizedHS B) ∧
      x.cost p (registerPart B) ≤ c*(normalizedHS (B-D)+x.δ^h*normalizedHS B) := by
  obtain ⟨c₁,hc₁,h₁⟩ := join_shift W₁ W₂ W K h C p hC hK
  obtain ⟨c₂,hc₂,h₂⟩ := sensor_drift W₁ W₂ W K h C p hC hK
  let n : ℝ := Fintype.card (ω₁ × ω₂)
  have hn : 1 ≤ n := by
    have : 1 ≤ Fintype.card (ω₁ × ω₂) := Fintype.card_pos
    simp only [n]
    exact_mod_cast this
  let P := ∑ i, ‖p.D i‖
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => norm_nonneg _
  let c₃ := 2*c₂*P+8*n*c₂*P
  let c₄ := 8*n*c₁*c₂*P+2*c₂*P*c₁+c₂
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  let c := 2*c₃+2*n+(4*n+4*n*c₁*(2*c₃+2*n))+8*n*c₁+2*c₄+1
  have hc : 0 < c := by positivity
  refine ⟨c,hc,fun x hs B D hB hD₁ hD₂ => ?_⟩
  let s := Real.sqrt x.δ
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  let F := registerPart B
  let ε := normalizedHS (B-D)
  let u := normalizedHS (B-auxHom x.α (ω₁ × ω₂) F)
  let j := normalizedHS ⁅x.J,auxHom x.α (ω₁ × ω₂) F⁆
  let L := x.cost p F
  let N := x.δ^h*normalizedHS B
  have hε : 0 ≤ ε := normalizedHS_nonneg _
  have hu : 0 ≤ u := normalizedHS_nonneg _
  have hL : 0 ≤ L := x.cost_nonneg p F
  have hj₀ : 0 ≤ j := normalizedHS_nonneg _
  have hN : 0 ≤ N := mul_nonneg (pow_nonneg x.pos.le _) (normalizedHS_nonneg _)
  have hj : j ≤ c₁*s*L := (h₁ x).2 F
  have hJ : ‖x.J-1‖ ≤ c₁*s := (h₁ x).1
  have hsc {a : ℝ} (ha : 2*a ≤ c) : a*s ≤ 1/2 := by
    have : 2*a*s ≤ c*s := mul_le_mul_of_nonneg_right ha hs₀
    linarith
  have hu₁ : u ≤ n*(2*ε+2*j+4*‖x.J-1‖*u) := x.part_lie hB hD₁
  have hu₂ : u ≤ 4*n*ε+4*n*c₁*(s*L) := by
    have k₁ : 4*n*c₁*s ≤ 1/2 := hsc (by simp only [c]; nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hn) hc₁) (add_nonneg hc₃ (zero_le_one.trans hn))])
    have k₂ : u ≤ n*(2*ε+2*(c₁*s*L)+4*(c₁*s)*u) := hu₁.trans (by gcongr)
    have k₃ : 4*n*c₁*s*u ≤ 1/2*u := mul_le_mul_of_nonneg_right k₁ hu
    linarith
  have hd (i : p.ι) : normalizedHS ⁅x.Rᴴ*siteHom x.α ω₂ (p.D i)*x.R,auxHom x.α ω₂ F⁆ ≤ 2*‖p.D i‖*(ε+u+j) := by
    have hR : ‖x.R‖ ≤ 1 ∧ ‖x.Rᴴ‖ ≤ 1 :=
      ⟨Rotor.norm_of_unit x.unitary₂.2,by rw [l2_opNorm_conjTranspose]; exact Rotor.norm_of_unit x.unitary₂.2⟩
    have k₁ : ‖x.Rᴴ*siteHom x.α ω₂ (p.D i)*x.R‖ ≤ ‖p.D i‖ := by
      have k₂ : ‖x.Rᴴ*siteHom x.α ω₂ (p.D i)‖ ≤ ‖p.D i‖ :=
        (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hR.2).trans (norm_siteHom _ _))
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hR.1).trans k₂)
    refine (x.second_lie (B:=B) F (hD₂ i)).trans ?_
    change 2*_*(ε+u+j) ≤ _
    gcongr
  have hL₁ : L ≤ 2*c₂*P*(ε+u+c₁*s*L)+c₂*s*L+n*N := by
    have k₁ : x.movement p F ≤ c₂*(2*P*(ε+u+c₁*s*L))+c₂*s*L := by
      refine (h₂ x F).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hc₂) le_rfl)
      refine (Finset.sum_le_sum fun i _ => (hd i).trans (?_ : _ ≤ 2*‖p.D i‖*(ε+u+c₁*s*L))).trans_eq ?_
      · gcongr
      · simp only [P,Finset.mul_sum,Finset.sum_mul]
    have k₂ : x.δ^h*normalizedHS F ≤ n*N := by
      have k₃ := registerPart_size B
      have k₄ : Real.sqrt (Fintype.card (ω₁ × ω₂)) ≤ n := by
        change Real.sqrt n ≤ n
        exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
      have k₅ := normalizedHS_nonneg B
      have k₆ := pow_nonneg x.pos.le h
      calc _ ≤ x.δ^h*(n*normalizedHS B) := mul_le_mul_of_nonneg_left (k₃.trans (by gcongr)) k₆
        _ = _ := by simp only [N]; ring
    change x.movement p F+x.δ^h*normalizedHS F ≤ _
    linarith
  have hL₂ : L ≤ (2*c₃+2*n)*(ε+N) := by
    have k₁ : c₄*s ≤ 1/2 := hsc (by simp only [c]; nlinarith [mul_nonneg (zero_le_one.trans hn) hc₁,mul_nonneg (mul_nonneg (zero_le_one.trans hn) hc₁) (add_nonneg hc₃ (zero_le_one.trans hn))])
    have k₂ : 2*c₂*P*u ≤ 2*c₂*P*(4*n*ε+4*n*c₁*(s*L)) := mul_le_mul_of_nonneg_left hu₂ (by positivity)
    have k₃ : c₄*s*L ≤ 1/2*L := mul_le_mul_of_nonneg_right k₁ hL
    have k₄ : L ≤ c₃*ε+c₄*s*L+n*N := by
      simp only [c₃,c₄]
      linarith
    have k₅ : 0 ≤ c₃*N := mul_nonneg hc₃ hN
    have k₆ : 0 ≤ n*ε := by positivity
    linarith
  have hc₅ : 2*c₃+2*n ≤ c := by
    simp only [c]
    nlinarith [mul_nonneg (zero_le_one.trans hn) hc₁,mul_nonneg (mul_nonneg (zero_le_one.trans hn) hc₁) (add_nonneg hc₃ (zero_le_one.trans hn))]
  have hs₁ : s ≤ 1 := Real.sqrt_le_one.mpr x.small
  have hεN : 0 ≤ ε+N := by positivity
  refine ⟨?_,hL₂.trans (mul_le_mul_of_nonneg_right hc₅ hεN)⟩
  have k₁ : s*L ≤ (2*c₃+2*n)*(ε+N) := (mul_le_of_le_one_left hL hs₁).trans hL₂
  have k₂ : 4*n*c₁*(s*L) ≤ 4*n*c₁*((2*c₃+2*n)*(ε+N)) := mul_le_mul_of_nonneg_left k₁ (by positivity)
  have k₃ : 4*n*ε ≤ 4*n*(ε+N) := by gcongr; linarith
  have k₄ : 4*n+4*n*c₁*(2*c₃+2*n) ≤ c := by
    simp only [c]
    nlinarith [mul_nonneg (zero_le_one.trans hn) hc₁]
  change u ≤ c*(ε+N)
  calc u ≤ (4*n+4*n*c₁*(2*c₃+2*n))*(ε+N) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right k₄ hεN

end Frame
end StringAtlas
end Kpz.Yangian.Corrected
