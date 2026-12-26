import Kpz.ThermalCorrected.WordCurrent

/-!
# The size of the averaged current

The induction over the blocks and the wave estimate for its last stage bound the current that is averaged over the words. All constants are chosen before the chain and the
registers.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing
open StringAtlas

theorem budget_mono (L : ℕ) {K K' : ℝ} (hK : 0 ≤ K) (h : K ≤ K') : budget L K ≤ budget L K' := by
  unfold budget
  dsimp only
  have : 0 ≤ K' := hK.trans h
  gcongr

/-- Registers that are ready for a larger bound are ready for a smaller one. -/
theorem ready_mono {L p s : ℕ} {K K' b : ℝ} (hK : 0 ≤ K) (h : K ≤ K') (H : Ready L K' b p s) : Ready L K b p s := by
  have h₁ := budget_mono L hK h
  have hb := H.positive
  have h₀ : 0 ≤ budget L K := zero_le_one.trans (le_max_left ..)
  refine ⟨hb,H.small,le_trans ?_ H.disc,H.size,le_trans ?_ H.scale,fun x hx => le_trans ?_ (H.admissible x hx)⟩
  · gcongr
  · gcongr
  · unfold Doublet.order
    gcongr

variable {d m k l : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ) (p : Sensor S₁ S₂)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)
include hη hS

/-- The bound on the averaged current in terms of the parameters of the scales. -/
def currentSize (Λ A₀ A₁ c Bm : ℝ) (M ρ w FL N : ℕ) (ν μ σ y s₁ θ : ℝ) : ℝ :=
  let ω := (2*c*y^2)^M*(levelSize Λ A₀ ρ w M ν+s₁*(c^(3*M+3)*θ))
  ω+(Real.sqrt (2*(2*M*FL+(ρ+3*w*M+w+1) : ℕ))*(A₁^(ρ+3*w*M+1)*(μ+restSize A₀ ρ w M ν M)+σ*(A₁*(1+M*(A₀*1)))+ω)+Real.sqrt (N*((c^(3*M+1)*θ)^8*(A₁*(1+M*(A₀*1))+Bm))))

set_option maxHeartbeats 1000000 in
theorem stage_current {μ₀ : ℝ} (hν : 0 ≤ μ₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hh : 1 ≤ h) {e : ℕ} (hm : 2*((h+2)*e)+1 ≤ m) (hw : (h+2)*e ≤ l) (hw' : (h+2)*e ≤ k) (hp : Inner p (l-(h+2)*e)) (he : 1 ≤ e) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∃ A₁ : ℝ, 1 ≤ A₁ ∧ ∃ Bf : ℝ, 0 < Bf ∧ ∀ {q : ℝ}, 2 ≤ q → ∃ χ : ℝ, 30 ≤ χ ∧ ∀ (M : ℕ) (B₁ : ℝ) (m₁ : ℕ),
      ∃ Bm : ℝ, 1 ≤ Bm ∧ ∃ c : ℝ, 1 ≤ c ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀) {z : ℝ}
        {V : Network HalfSpin.rows}, V.u = z⁻¹ → ∀ (a : Fin 3),
        (∀ L, SingleFrames X₁ X₂ X P z L h C₀) → (∀ L, SingleFrames W₁ W₂ W P z L h C₀) → ∀ {s N r ρ j : ℕ} {ν t ζ θ y s₁ σ δ : ℝ} {ϖ μ : ℕ → ℝ}, 0 ≤ ν → 0 ≤ t → 0 ≤ ζ → 0 < θ →
          t+(1/q)^r+(1/q)^j ≤ θ^8 → ζ ≤ θ^8 → 1 ≤ y → (1+y)*(1+Real.sqrt N) ≤ s₁ →
          Real.sqrt ((2*M*flipLength k l ((h+2)*e) ρ (3*((h+2)*e)*M) j : ℕ):ℝ) ≤ y →
          (2*c*y^2)^M*(levelSize Λ A₀ ρ ((h+2)*e) M ν+s₁*(c^(3*M+3)*θ))*c ≤ 1 →
          0 ≤ σ → 8*(|β| *t) ≤ σ^2 → 8*(|β| *δ) ≤ σ^2 → 0 ≤ μ M →
          ∀ {L : List (List ι)} (_ : L.flatten.Nodup), L.length = M → L.flatten ≠ [] → (∀ i < M, ϖ i^h ≤ θ^8) → LevelInputs P n τ z V (component a) h ρ k s N χ 1 ν t ζ ϖ μ L →
            ListBounds P n τ z h A₁ 1 t L.flatten → Lengths h e m k l ((h+2)*e) n s N r ρ (3*((h+2)*e)*M) j L.flatten.length → m₁+2*r+3 ≤ s → s+N+k+2*r+4+m₁ ≤ n+1 →
            ∀ {X₀ : Joint Ω d (n+1)}, X₀ᴴ = X₀ → ‖X₀-E.incoming L.flatten‖ ≤ δ → ∀ {Q : Word L → Joint Ω d (n+1)}, (∀ w, OnSites (endsSites n m₁) (Q w)) → (∀ w, ‖Q w‖ ≤ B₁) → ∀ k' : ℝ,
              thermalNorm (siteHom _ _ (bondEnergy η univ)+X₀) β (∑ w, ((Word.weight L w : ℝ):ℂ)•turnBy (carry P V n L w)ᴴ (imagAverage (cutEnergy η Ω (Q w)) β
                (plane k' N fun x => siteHom Ω (Cfg d (n+1)) (flow ξ S (n+1) (s+x+k-1) a)))) ≤
              currentSize Λ A₀ A₁ c Bm M ρ ((h+2)*e) (flipLength k l ((h+2)*e) ρ (3*((h+2)*e)*M) j) N ν (μ M) σ y s₁ θ*Real.sqrt N+
                σ*(N*(4*(1*Bf)+M*(A₀*1)))+N*(C₁*(1/q)^r+M*(22*Bm*θ^8)) := by
  obtain ⟨A₀,hA₀,Λ,hΛ,hstage⟩ := stage_levels X₁ X₂ X W₁ W₂ W h p hη hS β hν hC₀ hh hm hw hw' hp he hl
  obtain ⟨A₁,hA₁,hwave⟩ := stage_waves X₁ X₂ X W₁ W₂ W h hη hS β hν hC₀ hm hw' he hl hk
  obtain ⟨Bf,hBf,hflow⟩ := flow_bounds (η:=η) (ξ:=ξ) (S:=S) (β:=β)
  refine ⟨A₀,hA₀,Λ,hΛ,A₁,hA₁,Bf,hBf,fun {q} hq => ?_⟩
  obtain ⟨χ,hχ,hstage⟩ := hstage hq
  refine ⟨χ,hχ,fun M B₁ m₁ => ?_⟩
  obtain ⟨Bm,hBm,c,hc,hstage⟩ := hstage M (N₀:=1) zero_le_one
  obtain ⟨C₁,hC₁,hcur⟩ := words_current η ξ S β B₁ m₁ hq
  refine ⟨Bm,hBm,c,hc,C₁,hC₁,fun {Ω ι} _ _ _ {R γ P n τ} E {z V} hV a hX hW {s N r ρ j ν t ζ θ y s₁ σ δ ϖ μ} hν ht hζ hθ htiny hζθ hy hs₁ hG hsmall hσ hσt hσδ hμ {L} hL hLM hL₀ hϖ H hb len hs hn {X₀} hX₀ hX₀' {Q} hQ hQ' k' => ?_⟩
  have hone (i l : Cfg 2 1) : ‖component a i l‖ ≤ 1 := by
    have h₀ := component_norm a (l 0) (i 0)
    rwa [show (fun _ : Fin 1 => i 0) = i from funext fun x => by rw [Subsingleton.elim x 0],show (fun _ : Fin 1 => l 0) = l from funext fun x => by rw [Subsingleton.elim x 0]] at h₀
  obtain ⟨Y,hY,hY'⟩ := hstage E hV (component a) hone hX hW hν ht hζ hθ htiny hζθ hy hs₁ hG hk hsmall hL hLM.le (by rw [hLM]; exact hϖ) H len
  rw [hLM] at hY hY'
  obtain ⟨w,hw₀⟩ : ∃ w, w = (h+2)*e := ⟨_,rfl⟩
  rw [← hw₀] at hY len ⊢
  obtain ⟨FL,hFL⟩ : ∃ FL, FL = flipLength k l w ρ (3*w*M) j := ⟨_,rfl⟩
  rw [← hFL] at hY ⊢
  have hA₀' : 0 ≤ A₀ := by linarith
  have hΛ' : 0 ≤ Λ := by linarith
  have hc' : 0 ≤ c := by linarith
  have hs₁' : 0 ≤ s₁ := le_trans (by positivity) hs₁
  have hu : 0 ≤ restSize A₀ ρ w M ν M := by unfold restSize; positivity
  have hω : 0 ≤ (2*c*y^2)^M*(levelSize Λ A₀ ρ w M ν+s₁*(c^(3*M+3)*θ)) := by unfold levelSize; positivity
  obtain ⟨b₁,b₂,b₃⟩ := hb.bound L.flatten hL fun _ h => h
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈⟩ := len
  have hwaves := hwave E hL hL₀ (hX _) (hW _) b₂ b₁ (s:=s) (N:=N) (r:=r) (ρ:=ρ) (g:=3*w*M) (g₀:=2*M*FL) (t:=t) (σ:=σ) b₃ hσ hσt g₁ g₂ (hw₀ ▸ g₃) (by rw [← hw₀]; omega) g₇ (by rw [← hw₀]; omega)
    (N₀:=1) (μ:=μ M) (P₀:=M*(A₀*1)) (B:=Bm) zero_le_one hμ hu (by positivity) (by positivity) hω hY.form (hY.small true)
  rw [← hw₀] at hwaves
  have hcut (x : ℕ) (hx : x < N) : s+x+k-1+2 ≤ n+1 := by omega
  have hYn (x : Fin N) : ‖Y x‖ ≤ 4*(1*Bf)+M*(A₀*1) := by
    obtain ⟨Z,hZ⟩ := hY.form x
    exact cutform_norm hZ fun i l => hflow (hcut x x.isLt) i l
  let T := ∑ x : Fin N, ph k' (x.val:ℤ)•Y x
  have hT : ‖T‖ ≤ N*(4*(1*Bf)+M*(A₀*1)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => ?_).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
    rw [norm_smul,norm_ph,one_mul]
    exact hYn x
  have hK : (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X₀)ᴴ = siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X₀ := cutEnergy_herm η hX₀
  have hE : (E.energy L.flatten)ᴴ = E.energy L.flatten := cutEnergy_herm η (E.incoming_herm _)
  have k₁ : thermalNorm (E.energy L.flatten) β T ≤ _*Real.sqrt N := hwaves (fun x => ph k' (x.val:ℤ)) fun x => (norm_ph _ _).le
  have k₂ : thermalNorm (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X₀) β T ≤ thermalNorm (E.energy L.flatten) β T+σ*‖T‖ := by
    have k₃ := (size_transport (U:=1) (β:=β) (τ:=δ) hK hE (by simp) (by simp) (by
      rw [turn_one,RegisterEnds.energy,add_sub_add_left_eq_sub]
      exact hX₀') hσ hσδ T).1
    rwa [turn_one] at k₃
  have k₄ := hcur P V hL H.nonempty hQ hQ' (c:=fun x => s+x+k-1) (fun x hx => by omega) a (Y:=Y) (ζ:=M*(22*Bm*θ^8)) (fun x => hY' x) k'
  refine (thermalNorm_near hK k₄).trans (add_le_add (k₂.trans (add_le_add k₁ (mul_le_mul_of_nonneg_left hT hσ))) le_rfl)

end Kpz.ThermalCorrected
