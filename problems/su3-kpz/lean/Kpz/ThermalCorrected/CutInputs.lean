import Kpz.ThermalCorrected.OneCut

/-!
# The inputs of the wave estimate at one cut

For an observable that is a sum of averaged currents with operators on the registers, the hypotheses of the wave estimate at a cut follow from
the sizes of these operators, of their commutators with the rotor and of the remainder. The constants are exponential in the radius of the
observable.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section System
variable {d k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ) (η : Bond d) (p : Sensor S₁ S₂)

/-- An observable that is almost orthogonal to one side of a cut, up to a small part, has a small projection on this side. -/
theorem side_projection (β B : ℝ) {w : ℕ} (hw : w ≤ l) (hw' : w ≤ k) (hp : Inner p (l-w)) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d (n+1))} {s N : ℕ} {E : Joint α d (n+1)} {v τ : ℝ}
      (D : CutSystem W₁ W₂ W K h C η G T w s N E B v τ) (b : Bool) (x : Fin N) {Y Q : Joint α d (n+1)} {P κ : ℝ}, ‖Y‖ ≤ P → ‖Q‖ ≤ P → 0 ≤ κ →
      (∀ F, InSide T b (s+x+k) F → ‖gibbs E β (Fᴴ*(Y-Q))‖ ≤ κ*‖F‖) →
      thermalNorm (reference η α n (s+x) (s+x+(k+l+w))) β ((rowSides η (D.frame x) D.rows hw hp β).side K h C b
        (turnBy (rowMatrix T 0 (s+x+k)) Y*shift (cutEnergy η α (D.V x)) (reference η α n (s+x) (s+x+(k+l+w))) β)) ≤
          c*(Real.sqrt (P*(κ+16*(|β| *τ)*P))+thermalNorm (cutEnergy η α (D.V x)) β (turnBy (rowMatrix T 0 (s+x+k)) Q)) := by
  obtain ⟨c,hc,h₀⟩ := cut_close η β B (k+l+w) (by norm_num : (1:ℝ) < 2)
  refine ⟨2*c^2,by nlinarith,fun {n α} _ _ _ {δ G T s N E v τ} D b x {Y Q P κ} hY hQ hκ hR => ?_⟩
  have hxl := x.isLt
  have hsp := D.space
  let F := D.frame x
  let U := rowMatrix T 0 (s+x+k)
  let S := rowSides η F D.rows hw hp β
  let Ka := cutEnergy η α (D.V x)
  have hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1 := rowMatrix_unit 0 (s+x+k)
  have hKa : Kaᴴ = Ka := cutEnergy_herm η (D.V_herm x)
  have hP₀ : 0 ≤ P := (norm_nonneg _).trans hY
  have hτ : 0 ≤ |β| *τ := mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (D.near x))
  have hside {A : Joint α d (n+1)} : S.side K h C b (turnBy U A) = turnBy U A ↔ InSide T b (s+x+k) A := by
    cases b
    · exact future_iff η F D.rows hw hw' hp β
    · exact past_iff η F D.rows hw hp β
  let κ' := κ+16*(|β| *τ)*P
  have hκ' : 0 ≤ κ' := by positivity
  have hRem : Remainder Ka β (S.side K h C b) κ' (thermalNorm Ka β (turnBy U Q)) (turnBy U Y) (turnBy U Q) := by
    refine ⟨fun A hA => ?_,le_rfl⟩
    let A₀ := turnBy Uᴴ A
    have k₁ : A = turnBy U A₀ := (turnBy_restore hU.1 A).symm
    rw [k₁] at hA ⊢
    have k₂ := hR A₀ (hside.mp hA)
    have k₃ := gibbs_transport D.herm hKa hU.2 hU.1 (D.near x) (β:=β) (A₀ᴴ*(Y-Q))
    rw [turnBy_mul hU.2,turnBy_star,turnBy_sub] at k₃
    have k₄ : ‖A₀ᴴ*(Y-Q)‖ ≤ ‖A₀‖*(2*P) := by
      refine (norm_mul_le _ _).trans ?_
      rw [l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
    have k₅ := norm_sub_norm_le (gibbs Ka β ((turnBy U A₀)ᴴ*(turnBy U Y-turnBy U Q))) (gibbs E β (A₀ᴴ*(Y-Q)))
    rw [norm_sub_rev] at k₅
    have k₆ : 8*(|β| *τ)*‖A₀ᴴ*(Y-Q)‖ ≤ 8*(|β| *τ)*(‖A₀‖*(2*P)) := mul_le_mul_of_nonneg_left k₄ (by linarith)
    rw [turnBy_norm_eq hU.2]
    have k₇ : κ'*‖A₀‖ = κ*‖A₀‖+8*(|β| *τ)*(‖A₀‖*(2*P)) := by simp only [κ']; ring
    linarith
  have hcl := (h₀ (o:=s+x) (D.V_herm x) (D.V_sites x) (D.V_norm x)).1
  have k₁ := hRem.projection (S.isSide K h C b) hcl hκ' ((turnBy_norm_eq hU.2 Y).le.trans hY) ((turnBy_norm_eq hU.2 Q).le.trans hQ)
  refine k₁.trans ?_
  have k₂ : Real.sqrt (c^2*(2*P)*κ') ≤ 2*c^2*Real.sqrt (P*κ') := by
    rw [show c^2*(2*P)*κ' = (c^2*2)*(P*κ') by ring,Real.sqrt_mul (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have : 1 ≤ c^2 := one_le_pow₀ hc
    nlinarith
  have k₃ := thermalNorm_nonneg Ka β (turnBy U Q)
  have k₄ : 0 ≤ c^2*thermalNorm Ka β (turnBy U Q) := by positivity
  change _ ≤ 2*c^2*(Real.sqrt (P*κ')+thermalNorm Ka β (turnBy U Q))
  linarith

end System
/-- The commutator with a rotated operator. -/
theorem lie_turn_size {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {U : Mat ι} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (g X : Mat ι) :
    normalizedHS ⁅g,turnBy U X⁆ ≤ normalizedHS ⁅g,X⁆+2*‖⁅U,g⁆‖*normalizedHS X := by
  have hn : ‖Uᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact Rotor.norm_of_unit hU.2
  have h₁ : ⁅g,turnBy U X⁆ = turnBy U (⁅g,X⁆+(-(Uᴴ*⁅U,g⁆*X)+X*(Uᴴ*⁅U,g⁆))) := by
    have k₁ : U*(Uᴴ*⁅U,g⁆*X)*Uᴴ = ⁅U,g⁆*X*Uᴴ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hU.1,Matrix.one_mul]
    have k₂ : Uᴴ*⁅U,g⁆*Uᴴ = g*Uᴴ-Uᴴ*g := by
      rw [Ring.lie_def,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hU.2,Matrix.one_mul,Matrix.mul_assoc Uᴴ (g*U),Matrix.mul_assoc g,hU.1,Matrix.mul_one]
    have k₃ : U*(X*(Uᴴ*⁅U,g⁆))*Uᴴ = U*X*(g*Uᴴ-Uᴴ*g) := by rw [← k₂]; simp only [Matrix.mul_assoc]
    simp only [turnBy]
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,k₃,Matrix.mul_neg,Matrix.neg_mul,k₁]
    simp only [Ring.lie_def,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have hx := normalizedHS_nonneg X
  have h₂ : ‖Uᴴ*⁅U,g⁆‖ ≤ ‖⁅U,g⁆‖ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  rw [h₁,hs_turn hU.2]
  refine (normalizedHS_add_le _ _).trans (add_le_add le_rfl ((normalizedHS_add_le _ _).trans ?_))
  rw [Size.hs.neg]
  have h₃ := (Scatter.hs_mul_left (Uᴴ*⁅U,g⁆) X).trans (mul_le_mul_of_nonneg_right h₂ hx)
  have h₄ := (Scatter.hs_mul_right X (Uᴴ*⁅U,g⁆)).trans (mul_le_mul_of_nonneg_left h₂ hx)
  linarith

theorem lie_size {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {g : Mat ι} (hg : ‖g‖ ≤ 1) (X : Mat ι) : normalizedHS ⁅g,X⁆ ≤ 2*normalizedHS X := by
  have hx := normalizedHS_nonneg X
  rw [Ring.lie_def,sub_eq_add_neg]
  refine (normalizedHS_add_le _ _).trans ?_
  rw [Size.hs.neg]
  have h₃ := (Scatter.hs_mul_left g X).trans (mul_le_of_le_one_left hx hg)
  have h₄ := (Scatter.hs_mul_right X g).trans (mul_le_of_le_one_right hx hg)
  linarith

section Inputs
variable {d m : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  (K : ℝ) (h : ℕ) (C : ℝ)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)
include hη hS

/-- The size and the commutators of an observable at a cut. -/
theorem cut_sizes (hC : 0 ≤ C) (hK : 0 ≤ K) (B : ℝ) {w : ℕ} (hw : 2*w+1 ≤ m) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d (n+1))}, RowField X₁ X₂ X K h C G T w →
      ∀ {c R ρ g : ℕ} {N μ a e P : ℝ} {O : Fin 2 → Fin 2 → Mat α} {E Y V : Joint α d (n+1)}, CutForm K h η ξ S β G T c R ρ g N μ a e P O E Y →
        R+m+2 ≤ ρ → ρ+g+w+m ≤ c → c+2+(ρ+g+w) ≤ n+1 → Vᴴ = V → V ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) → ‖V‖ ≤ B →
        turnBy (rowMatrix T 0 (c+1)) Y ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) ∧ ‖Y‖ ≤ A*(N+P) ∧
        (∀ Q : Joint α d (n+1), turnBy (rowMatrix T 0 (c+1)) Q ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) →
          thermalNorm (cutEnergy η α V) β (turnBy (rowMatrix T 0 (c+1)) Q) ≤ A^(ρ+g+1)*normalizedHS Q) ∧
        thermalNorm (cutEnergy η α V) β (turnBy (rowMatrix T 0 (c+1)) Y) ≤ A^(ρ+g+1)*(μ+e) ∧
        ∀ i i', thermalNorm (cutEnergy η α V) β ⁅auxHom α (Cfg d (n+1)) (G.at' 0 i i'),turnBy (rowMatrix T 0 (c+1)) Y⁆ ≤ A^(ρ+g+1)*(a+e+δ*μ) := by
  obtain ⟨c₁,hc₁,h₁⟩ := window_size η β B
  obtain ⟨A₂,hA₂,h₂⟩ := field_commute X₁ X₂ X K h C hC hK
  obtain ⟨B₀,hB,h₃⟩ := flow_bounds η ξ S β
  let c₂ := c₁^(2*w+3)
  have hc₂ : 1 ≤ c₂ := one_le_pow₀ hc₁
  let u := 8*(B₀+1)*(A₂+1)
  have hu : 1 ≤ u := by simp only [u]; nlinarith [mul_nonneg hB.le hA₂]
  have hA : 1 ≤ 2*u*c₂ := by nlinarith
  refine ⟨2*u*c₂,hA,fun {n α} _ _ _ {δ G T} F {c R ρ g N μ a e P O E Y V} Z hρ hc hn hVh hVs hVn => ?_⟩
  have hT := F.rows
  have hδ := F.pos
  have hδ' := F.small
  have hN : 0 ≤ N := (norm_nonneg _).trans (Z.entry 0 0)
  have hP : 0 ≤ P := (norm_nonneg _).trans Z.bound
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans (Z.size 0 0)
  have he : 0 ≤ e := (normalizedHS_nonneg _).trans Z.rest
  have ha : 0 ≤ a := (wobble_nonneg K h hδ.le G _).trans (Z.drift 0 0)
  let J := cutFlow η ξ S β α n c R
  have hJ := h₃ (n:=n) (c:=c) (R:=R) (α:=α) (by omega)
  let y := c-ρ
  let U : Joint α d (n+1) := passage T y (c+1)
  let M := carried O J+E
  have hrow (x : ℕ) : (rowMatrix T 0 x : Joint α d (n+1))*(rowMatrix T 0 x)ᴴ = 1 ∧ (rowMatrix T 0 x)ᴴ*(rowMatrix T 0 x : Joint α d (n+1)) = 1 := rowMatrix_unit 0 x
  have hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1 := passage_unit _ _
  have hYU : turnBy (rowMatrix T 0 (c+1)) Y = turnBy U M := by
    change _ = turnBy U (carried O J+E)
    rw [← Z.form,turnBy_comp,passage_row]
  have hUs : U ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) := box_mono (by omega) (by omega) (hT.passage_sites (show y ≤ c+1 by omega))
  have hMs : M ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) :=
    Submodule.add_mem _ (carried_box O fun i l => box_mono (by omega) (by omega) (hJ i l).2) (box_mono (by omega) (by omega) Z.inside)
  have hMn : ‖M‖ ≤ 4*(N*B₀)+P := (norm_add_le _ _).trans (add_le_add (carried_norm Z.entry fun i l => (hJ i l).1) Z.bound)
  have hMh : normalizedHS M ≤ 4*(μ*B₀)+e := (normalizedHS_add_le _ _).trans (add_le_add (carried_size Z.size fun i l => (hJ i l).1) Z.rest)
  have hYs : turnBy (rowMatrix T 0 (c+1)) Y ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) := by
    rw [hYU]
    exact turn_box hUs hMs
  have hu₁ : 1 ≤ u*c₂ := one_le_mul_of_one_le_of_one_le hu hc₂
  have hpow : ((ρ+1 : ℕ):ℝ)*u*c₂^(ρ+g+1) ≤ (2*u*c₂)^(ρ+g+1) := by
    have k₁ : ((ρ+1 : ℕ):ℝ) ≤ 2^(ρ+g+1) := by
      have : ρ+1 ≤ 2^(ρ+g+1) := by
        have := Nat.lt_two_pow_self (n:=ρ+g+1)
        omega
      exact_mod_cast this
    rw [mul_pow,mul_pow]
    gcongr
    exact le_self_pow₀ hu (by omega)
  have hsize (Z' : Joint α d (n+1)) (hZ : Z' ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w))) : thermalNorm (cutEnergy η α V) β Z' ≤ c₂^(ρ+g+1)*normalizedHS Z' := by
    have k₀ : c+2+(ρ+g+w) = c-(ρ+g+w)+(2*(ρ+g+w)+2) := by omega
    rw [k₀] at hZ hVs
    refine (h₁ (by omega) hVh hVs hVn hZ).trans (mul_le_mul_of_nonneg_right ?_ (normalizedHS_nonneg _))
    rw [← pow_mul]
    refine pow_le_pow_right₀ hc₁ ?_
    nlinarith
  have hc₂' : 0 ≤ c₂^(ρ+g+1) := by positivity
  have hu₂ : 1 ≤ ((ρ+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos ρ
  refine ⟨hYs,?_,fun Q hQ => ?_,?_,fun i i' => ?_⟩
  · have k₁ : ‖Y‖ = ‖M‖ := by rw [← turnBy_norm_eq (hrow (c+1)).2 Y,hYU,turnBy_norm_eq hU.2]
    rw [k₁]
    refine hMn.trans ?_
    have k₂ : u ≤ 2*u*c₂ := by nlinarith
    have k₃ : 4*(N*B₀)+P ≤ u*(N+P) := by
      simp only [u]
      nlinarith [mul_nonneg hN hB.le,mul_nonneg hP hB.le,mul_nonneg hA₂ (mul_nonneg hN hB.le),mul_nonneg hA₂ (mul_nonneg hP hB.le),mul_nonneg hA₂ hN,mul_nonneg hA₂ hP]
    exact k₃.trans (mul_le_mul_of_nonneg_right k₂ (by positivity))
  · refine (hsize _ hQ).trans ?_
    rw [hs_turn (hrow _).2]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hpow) (normalizedHS_nonneg _)
    exact le_mul_of_one_le_left hc₂' (one_le_mul_of_one_le_of_one_le hu₂ hu)
  · refine (hsize _ hYs).trans ?_
    rw [hYU,hs_turn hU.2]
    have k₁ : 4*(μ*B₀)+e ≤ u*(μ+e) := by
      simp only [u]
      nlinarith [mul_nonneg hμ hB.le,mul_nonneg he hB.le,mul_nonneg hA₂ (mul_nonneg hμ hB.le),mul_nonneg hA₂ (mul_nonneg he hB.le),mul_nonneg hA₂ hμ,mul_nonneg hA₂ he]
    calc _ ≤ c₂^(ρ+g+1)*(1*(u*(μ+e))) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hMh.trans k₁) hc₂'
      _ ≤ c₂^(ρ+g+1)*(((ρ+1 : ℕ):ℝ)*(u*(μ+e))) := by gcongr
      _ = ((ρ+1 : ℕ):ℝ)*u*c₂^(ρ+g+1)*(μ+e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  · let x : Joint α d (n+1) := auxHom α (Cfg d (n+1)) (G.at' 0 i i')
    have hx : ‖x‖ ≤ 1 := (aux_norm_le _).trans (G.entry_norm i i')
    have hxs : x ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) := OnSites.aux _
    have k₁ : ‖⁅U,x⁆‖ ≤ ((ρ+1 : ℕ):ℝ)*(A₂*δ) := by
      have := (h₂ F (by omega) (show m ≤ y by omega) (show y ≤ c+1 by omega) (by omega)).1 i i'
      rwa [show c+1-y = ρ+1 by omega] at this
    have k₂ : normalizedHS ⁅x,carried O J⁆ ≤ 4*(2*a*B₀) := by
      have e₁ : ⁅x,carried O J⁆ = ∑ i₁, ∑ l₁, ⁅x,auxHom α (Cfg d (n+1)) (O i₁ l₁)⁆*J i₁ l₁ := by
        have e₂ (i₁ l₁ : Fin 2) : Commute x (J i₁ l₁) := aux_site_comm _ _
        simp only [carried,lie_sum]
        refine sum_congr rfl fun i₁ _ => sum_congr rfl fun l₁ _ => ?_
        rw [Ring.lie_def,Ring.lie_def,Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        rw [(e₂ i₁ l₁).eq]
      rw [e₁]
      refine (hs_sum _ fun i₁ => hs_sum _ fun l₁ => ?_).trans (sum_four (f:=fun _ _ => 2*a*B₀) fun _ _ => le_rfl)
      refine (Scatter.hs_mul_right _ _).trans (mul_le_mul ?_ (hJ i₁ l₁).1 (norm_nonneg _) (by positivity))
      have e₂ : ⁅x,auxHom α (Cfg d (n+1)) (O i₁ l₁)⁆ = auxHom α (Cfg d (n+1)) ⁅G.at' 0 i i',O i₁ l₁⁆ := by
        simp only [x,Ring.lie_def,map_sub,map_mul]
      rw [e₂,hs_register]
      have e₃ := Z.drift i₁ l₁
      have e₄ : 0 ≤ δ^h*normalizedHS (O i₁ l₁) := mul_nonneg (by positivity) (normalizedHS_nonneg _)
      refine (Rotor.drift_entry _ _ _ _).trans ?_
      unfold wobble at e₃
      linarith
    have k₃ : normalizedHS ⁅x,M⁆ ≤ 4*(2*a*B₀)+2*e := by
      simp only [M]
      rw [lie_add]
      exact (normalizedHS_add_le _ _).trans (add_le_add k₂ ((lie_size hx E).trans (by linarith [Z.rest])))
    have k₄ : ⁅x,turnBy (rowMatrix T 0 (c+1)) Y⁆ ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) := by
      rw [Ring.lie_def]
      exact Submodule.sub_mem _ (OnSites.mul hxs hYs) (OnSites.mul hYs hxs)
    refine (hsize _ k₄).trans ?_
    have k₅ : normalizedHS ⁅x,turnBy (rowMatrix T 0 (c+1)) Y⁆ ≤ ((ρ+1 : ℕ):ℝ)*u*(a+e+δ*μ) := by
      rw [hYU]
      refine (lie_turn_size hU x M).trans ((add_le_add k₃ (mul_le_mul (mul_le_mul_of_nonneg_left k₁ (by norm_num)) hMh (normalizedHS_nonneg _) (by positivity))).trans ?_)
      set r : ℝ := ((ρ+1 : ℕ):ℝ)
      have q₀ : 0 ≤ δ*μ := by positivity
      have q₁ : 2*(r*(A₂*δ))*(4*(μ*B₀)+e) ≤ r*(8*A₂*B₀*(δ*μ)+2*A₂*e) := by
        have : δ*e ≤ e := mul_le_of_le_one_left he hδ'
        calc _ = r*(8*A₂*B₀*(δ*μ)+2*A₂*(δ*e)) := by ring
          _ ≤ _ := by gcongr
      have q₂ : 4*(2*a*B₀)+2*e ≤ r*(8*B₀*a+2*e) := by
        have : 0 ≤ 8*B₀*a+2*e := by positivity
        nlinarith
      have q₃ : 8*B₀*a+2*e+(8*A₂*B₀*(δ*μ)+2*A₂*e) ≤ u*(a+e+δ*μ) := by
        simp only [u]
        nlinarith [mul_nonneg hB.le ha,mul_nonneg hB.le he,mul_nonneg hB.le q₀,mul_nonneg hA₂ (mul_nonneg hB.le ha),mul_nonneg hA₂ (mul_nonneg hB.le he),
          mul_nonneg hA₂ (mul_nonneg hB.le q₀),mul_nonneg hA₂ ha,mul_nonneg hA₂ he,mul_nonneg hA₂ q₀]
      calc _ ≤ r*(8*B₀*a+2*e)+r*(8*A₂*B₀*(δ*μ)+2*A₂*e) := add_le_add q₂ q₁
        _ = r*(8*B₀*a+2*e+(8*A₂*B₀*(δ*μ)+2*A₂*e)) := by ring
        _ ≤ r*(u*(a+e+δ*μ)) := mul_le_mul_of_nonneg_left q₃ (by positivity)
        _ = _ := by ring
    calc _ ≤ c₂^(ρ+g+1)*(((ρ+1 : ℕ):ℝ)*u*(a+e+δ*μ)) := mul_le_mul_of_nonneg_left k₅ hc₂'
      _ = ((ρ+1 : ℕ):ℝ)*u*c₂^(ρ+g+1)*(a+e+δ*μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)

end Inputs
end Kpz.ThermalCorrected
