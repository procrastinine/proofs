import Kpz.ThermalCorrected.Stage

/-!
# The step of the recursion over the blocks of registers

The average over a block of registers gives observables of the same form for the longer list of registers. The small part on the side of the first sites comes from the
single terms of the average. The wave estimate for the longer list then gives the small part on the other side.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

namespace StageNumbers
variable {χ B ε ω F v s x y : ℝ} (H : StageNumbers χ B ε ω F v s x y)

theorem smaller {F' : ℝ} (H : StageNumbers χ B ε ω F v s x y) (hF : 0 ≤ F') (h : F' ≤ F) : StageNumbers χ B ε ω F' v s x y :=
  { H with
    size := hF
    fits := le_trans (mul_le_mul_of_nonneg_left (by linarith) (by have := H.large; positivity)) H.fits }

include H

/-- The numbers for a direct use of the wave estimate. -/
theorem flip_numbers {A b κ t : ℝ} (hA : 0 ≤ A) (hA' : A ≤ χ) (hb : 0 ≤ b) (hb' : 16*b ≤ χ) (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hv : κ+t ≤ v) :
    κ+16*(b*t)*B ≤ ε^8 ∧ ω+F+A*(B*ε^4) ≤ B := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := H.basic
  have hB := H.bound
  have hω := H.wave
  have hF := H.size
  have hε := H.pos
  constructor
  · refine H.neglect (c:=2*χ) (by nlinarith) ?_
    have k₁ : κ ≤ B*v := (by linarith : κ ≤ v).trans (le_mul_of_one_le_left H.error hB)
    have k₂ : t*B ≤ B*v := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k₃ : 16*(b*t)*B ≤ χ*(B*v) := by
      calc _ = 16*b*(t*B) := by ring
        _ ≤ χ*(B*v) := mul_le_mul hb' k₂ (by positivity) (by linarith)
    have k₄ : 0 ≤ B*v := mul_nonneg (by linarith) H.error
    nlinarith
  · have k₂ : 24*(ω+F) ≤ B := (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)).trans H.fits
    have k₃ : 24*χ*(s*ε) ≤ 1 := (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)).trans H.small
    have k₅ : A*(B*ε^4) ≤ χ*(s*ε)*B := by
      calc _ ≤ χ*(B*ε) := by gcongr
        _ = χ*(1*ε)*B := by ring
        _ ≤ _ := by gcongr
    have k₆ : 24*(χ*(s*ε)*B) ≤ B := by
      calc _ = 24*χ*(s*ε)*B := by ring
        _ ≤ 1*B := mul_le_mul_of_nonneg_right k₃ (by linarith)
        _ = B := one_mul B
    linarith

end StageNumbers

theorem stageSize_mono {Λ Λ' A A' u a ϖ μ : ℝ} (hΛ : 1 ≤ Λ) (h : Λ ≤ Λ') (hA : 1 ≤ A) (h' : A ≤ A') (hu : 0 ≤ u) (ha : 0 ≤ a) (hϖ : 0 ≤ ϖ) (hμ : 0 ≤ μ) (ρ g w : ℕ) :
    0 ≤ stageSize Λ A ρ g w u a ϖ μ ∧ stageSize Λ A ρ g w u a ϖ μ ≤ stageSize Λ' A' ρ g w u a ϖ μ := by
  have hΛ₀ : 0 ≤ Λ := by linarith
  have hA₀ : 0 ≤ A := by linarith
  have hΛ₀' : 0 ≤ Λ' := by linarith
  have hA₀' : 0 ≤ A' := by linarith
  unfold stageSize
  constructor
  · positivity
  · gcongr

variable {d m k l : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ) (p : Sensor S₁ S₂)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)

/-- The size of the small part at the end of one stage. -/
def stageWave (χ B ε₁ s₁ ε₂ G₁ G₂ ω F : ℝ) (N : ℕ) : ℝ :=
  χ*(Real.sqrt G₂*(24*χ^3*(Real.sqrt G₁*(ω+F)+s₁*(B*ε₁))+F)+(Real.sqrt G₂+Real.sqrt N)*(χ*B*ε₂))

include hη hS

set_option maxHeartbeats 6000000 in
/-- One stage of the recursion. The number of blocks increases by one. -/
theorem stage_step {μ₀ : ℝ} (hν : 0 ≤ μ₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hh : 1 ≤ h) {e : ℕ} (hm : 2*((h+2)*e)+1 ≤ m) (hw : (h+2)*e ≤ l) (hw' : (h+2)*e ≤ k) (hp : Inner p (l-(h+2)*e)) (he : 1 ≤ e) (hl : 1 ≤ l) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {q : ℝ}, 2 ≤ q → ∃ χ₀ : ℝ, 30 ≤ χ₀ ∧ ∀ {χ : ℝ}, χ₀ ≤ χ →
      ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀) {z : ℝ}
        {V : Network HalfSpin.rows}, V.u = z⁻¹ → ∀ (O₀ : Mat (Cfg 2 1)) {T : List ι} {L : List (List ι)} (hA : L.flatten.Nodup) (hD : (T++L.flatten).Nodup), T ≠ [] →
          (∀ L, SingleFrames X₁ X₂ X P z L h C₀) → (∀ L, SingleFrames W₁ W₂ W P z L h C₀) →
        ∀ {ϖ t : ℝ}, ListBounds P n τ z h χ ϖ t (T++L.flatten) → χ*Real.sqrt ϖ ≤ 1 → ∀ {s N r ρ g j g₀ : ℕ}, Lengths h e m k l ((h+2)*e) n s N r ρ g j (T++L.flatten).length →
          ∀ {N₀ N₁ μ μ₁ a u P₀ B κ ω ε₁ ε₂ v₁ v₂ s₁ s₂ ζ : ℝ} {Y : Fin N → Joint Ω d (n+1)}, Stage ξ S β E z h r ρ k s L.flatten hA g g₀ N₀ μ a u P₀ B κ ω (R.amplitude V O₀ L) Y →
            0 ≤ N₀ → 0 ≤ μ → 0 ≤ a → 0 ≤ u → 0 ≤ P₀ → 0 ≤ κ → 0 ≤ ζ → χ*(4*N₀+(P₀+A₀*N₀)) ≤ B →
            (∀ T', T' <:+ T → ∀ x : Fin N, Exchanged (R.sort V L.flatten T') (P.list (n+1) L.flatten 0 (s+x+k-1-ρ) : Joint Ω d (n+1)) (P.list (n+1) T' 0 (s+x+k-1-ρ) : Joint Ω d (n+1)) ζ) →
            κ+t+(1/q)^r+(1/q)^j+ϖ^h ≤ v₁ → 24*χ^3*(B*ε₁^8)+(2*ζ+20*t)*B+t+(1/q)^r+(1/q)^j+ϖ^h ≤ v₂ →
            StageNumbers χ B ε₁ ω (stageSize Λ A₀ ρ g ((h+2)*e) u a ϖ μ) v₁ s₁ (Real.sqrt (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀ : ℕ)) (Real.sqrt N) →
            StageNumbers χ (χ*B) ε₂ (24*χ^3*(Real.sqrt (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀ : ℕ)*(ω+stageSize Λ A₀ ρ g ((h+2)*e) u a ϖ μ)+s₁*(B*ε₁)))
              (stageSize Λ A₀ ρ g ((h+2)*e) u a ϖ μ) v₂ s₂
              (Real.sqrt (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+(flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀) : ℕ)) (Real.sqrt N) →
            (∀ i l, ‖R.amplitude V O₀ (T::L) i l‖ ≤ N₁) → (∀ i l, normalizedHS (R.amplitude V O₀ (T::L) i l) ≤ μ₁) →
            ∃ Y', Stage ξ S β E z h r ρ k s (T++L.flatten) hD (g+3*((h+2)*e)) (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+(flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀))
                N₁ μ₁ (4*a+5124*ϖ*μ) (u+A₀^(ρ+g+(h+2)*e+1)*(a+2*ϖ*μ)) (P₀+A₀*N₀) (χ*(χ*B)) (χ*(χ*B*ε₂^8))
                (stageWave χ B ε₁ s₁ ε₂ (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀ : ℕ)
                  (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+(flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀) : ℕ) ω (stageSize Λ A₀ ρ g ((h+2)*e) u a ϖ μ) N)
                (R.amplitude V O₀ (T::L)) Y' ∧
              ∀ x, ‖Y' x-∑ j : Fin T.length, (((T.length:ℝ)⁻¹:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V L.flatten (T.drop (T.length-j)))ᴴ)
                (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x))‖ ≤ (2*ζ+20*t)*B := by
  obtain ⟨C,hC,hfield,Λ₁,hΛ₁,hflip⟩ := list_flip X₁ X₂ X W₁ W₂ W h p hη hS β hν hC₀ hm hw hw' hp he hl
  obtain ⟨A₂,hA₂,hblock⟩ := block_step X₁ X₂ X h C β hη hS hC hm
  obtain ⟨A₃,hA₃,Λ₃,hΛ₃,htail⟩ := tail_wave X₁ X₂ X W₁ W₂ W h p hη hS β hν hC₀ hh hm hw hw' hp he hl
  obtain ⟨Bf,hBf,hflow⟩ := flow_bounds η ξ S β
  refine ⟨A₂+A₃,by linarith,Λ₁+Λ₃,by linarith,fun {q} hq => ?_⟩
  obtain ⟨A₁,hA₁,hflip⟩ := hflip hq
  obtain ⟨χ₃,hχ₃,htail⟩ := htail hq
  let χ₀ := A₁+χ₃+16*|β|+4*Bf+(5*(‖η.h‖+2*μ₀)+5)
  have hβ := abs_nonneg β
  have hηn := norm_nonneg η.h
  refine ⟨χ₀,by simp only [χ₀]; linarith,fun {χ} hχ {Ω ι} _ _ _ {R γ P n τ} E {z V} hV O₀ {T L} hA hD hT₀ hX hW {ϖ t} hb hϖ {s N r ρ g j g₀} len
    {N₀ N₁ μ μ₁ a u P₀ B κ ω ε₁ ε₂ v₁ v₂ s₁ s₂ ζ Y} H hN₀ hμ ha hu hP₀ hκ hζ hNB hex hv₁ hv₂ num₁ num₂ hN₁ hμ₁ => ?_⟩
  have x₁ : A₁ ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₂ : χ₃ ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₄ : 16*|β| ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₅ : 4*Bf ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₆ : 5*(‖η.h‖+2*μ₀)+5 ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have hχ₁ : 1 ≤ χ := num₁.basic.1
  have hB := num₁.bound
  let A := L.flatten
  let D := T++A
  let w := (h+2)*e
  let F := stageSize (Λ₁+Λ₃) (A₂+A₃) ρ g w u a ϖ μ
  let G₁ := flipLength k l w ρ (g+3*w) j+g₀
  let G₂ := flipLength k l w ρ (g+3*w) j+G₁
  let p₀ : ℝ := (T.length:ℝ)⁻¹
  have hTl : 0 < T.length := List.length_pos_iff.mpr hT₀
  have hTr : (0:ℝ) < T.length := by exact_mod_cast hTl
  have hp₀ : 0 ≤ p₀ := by positivity
  have hp₁ : ∑ _j : Fin T.length, p₀ = 1 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; exact mul_inv_cancel₀ hTr.ne'
  have hq₀ : 0 ≤ 1/q := by have : 0 < q := by linarith
                           positivity
  have hqr : 0 ≤ (1/q)^r := pow_nonneg hq₀ _
  have hqj : 0 ≤ (1/q)^j := pow_nonneg hq₀ _
  obtain ⟨lr,lk,ll,ls,le₁,le₂,le₃,lf⟩ := id len
  have hwn : (h+2)*e ≤ n+1 := by omega
  have hen : e ≤ n+1 := (Nat.le_mul_of_pos_left e (Nat.succ_pos _)).trans hwn
  obtain ⟨hTn,-,hTA⟩ := List.nodup_append.mp hD
  have hdisj (i : ι) (hi : i ∈ T) : i ∉ A := fun h' => hTA i hi i h' rfl
  have hsubA (i : ι) (hi : i ∈ A) : i ∈ D := List.mem_append_right _ hi
  have hsubT (i : ι) (hi : i ∈ T) : i ∈ D := List.mem_append_left _ hi
  obtain ⟨d₁,d₂,d₃⟩ := hb.bound D hD fun _ hi => hi
  obtain ⟨a₁,a₂,-⟩ := hb.bound A hA hsubA
  obtain ⟨t₁,t₂,-⟩ := hb.bound T hTn hsubT
  have hwA := R.weight_nonneg z A
  have hwT := R.weight_nonneg z T
  have hwD := R.weight_nonneg z D
  have hlam := pow_nonneg (P.load_nonneg D) (h+1)
  have hstate : RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ₀) h D ≤ t :=
    (flip_error (A₂:=0) (by linarith) x₆ (by linarith) (by positivity) hlam (pow_nonneg hwD (h+1)) d₃).2
  have ht : 0 ≤ t := (E.stateError_nonneg h D hen).trans hstate
  have hϖ₀ : 0 ≤ ϖ := hwD.trans d₂
  have hϖ₁ : ϖ ≤ 1 := (flip_small (A₂:=0) hχ₁ (by linarith) hϖ₀ hϖ).1
  have hϖh : 0 ≤ ϖ^h := pow_nonneg hϖ₀ h
  have hϖh' : ϖ^h ≤ ϖ := by simpa using pow_le_pow_of_le_one hϖ₀ hϖ₁ hh
  have hField (L' : List ι) (hL : L'.Nodup) (hL' : L' ≠ []) (hw : R.weight z L' ≤ ϖ) : RowField X₁ X₂ X 64 h C (R.rotor z L' hL) (P.short h n L') w :=
    hfield P hL hL' (hX L') (hw.trans hϖ₁) n
  have hYB (x : Fin N) : ‖Y x‖ ≤ B := by
    obtain ⟨Z,hZ⟩ := H.form x
    have hc : s+x+k-1+2 ≤ n+1 := by have := x.isLt; omega
    refine (cutform_norm hZ (hflow (R:=r) hc)).trans (le_trans ?_ hNB)
    have : 4*(N₀*Bf) ≤ χ*(4*N₀) := by nlinarith
    have : P₀ ≤ χ*P₀ := le_mul_of_one_le_left hP₀ hχ₁
    have : 0 ≤ χ*((A₂+A₃)*N₀) := by positivity
    linarith
  -- the average over the block
  have hsuf (j : Fin T.length) : (T.drop (T.length-j)).Nodup := hTn.sublist (List.drop_sublist _ _)
  have hx (x : Fin N) : ∃ E' Y', CutForm 64 h η ξ S β (R.rotor z D hD) (P.short h n D) (s+x+k-1) r ρ (g+3*w) (4*N₀) (4*μ) (4*a+(5120*R.weight z T+4*ϖ^h)*μ)
            (u+A₂^(ρ+g+w+1)*(a+(R.weight z T+ϖ^h)*μ)) (P₀+A₂*N₀) (R.amplitude V O₀ (T::L)) E' Y' ∧
          (∀ L' : List ι, (∀ i ∈ L', i ∉ D) → (∀ i l, R.amplitude V O₀ (T::L) i l ∈ R.commutant L') ∧ R.Free L' Y') ∧
          ‖Y'-∑ j : Fin T.length, (((T.length:ℝ)⁻¹:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V A (T.drop (T.length-j)))ᴴ)
            (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x))‖ ≤ (2*ζ+20*(n+1 : ℕ)*P.load D^(h+1))*‖Y x‖ := by
    obtain ⟨Z,hZ⟩ := H.form x
    have hO : R.amplitude V O₀ (T::L) = fun i l => ∑ j : Fin T.length, (((T.length:ℝ)⁻¹:ℝ):ℂ)•R.next V z A (T.drop (T.length-j)) (hsuf j) (R.amplitude V O₀ L) i l := by
      funext i l
      exact R.amplitude_cons V hV O₀ hD hsuf i l
    rw [hO]
    exact hblock P hV hD hA hT₀ (fun hA₀ => hField A hA hA₀ a₂) (fun T' hT' hs hT₁ => hField T' hT' hT₁ (hb.bound T' hT' fun i hi => hsubT i (hs.subset hi)).2.1)
      (t₂.trans hϖ₁) d₁ hZ (pow_le_pow_left₀ hwA a₂ h) (pow_le_pow_left₀ hwD d₂ h) (fun L' hL' => H.free L' hL' x) (fun T' hT' => hex T' hT' x) lr
      (by omega) (by have := x.isLt; omega) hsuf
  choose Z' Y' hZ' hfree' hY' using hx
  have hΛ : 0 ≤ Λ₁+Λ₃ := by linarith
  have hA₂₃ : A₂ ≤ A₂+A₃ := by linarith
  have hZ₂ (x : Fin N) : CutForm 64 h η ξ S β (R.rotor z D hD) (P.short h n D) (s+x+k-1) r ρ (g+3*w) (4*N₀) (4*μ) (4*a+5124*ϖ*μ)
      (u+(A₂+A₃)^(ρ+g+w+1)*(a+2*ϖ*μ)) (P₀+(A₂+A₃)*N₀) (R.amplitude V O₀ (T::L)) (Z' x) (Y' x) := by
    refine (hZ' x).mono le_rfl le_rfl le_rfl ?_ ?_ (by nlinarith)
    · have : (5120*R.weight z T+4*ϖ^h)*μ ≤ 5124*ϖ*μ := mul_le_mul_of_nonneg_right (by linarith) hμ
      linarith
    · have : (R.weight z T+ϖ^h)*μ ≤ 2*ϖ*μ := mul_le_mul_of_nonneg_right (by linarith) hμ
      gcongr
  let Yₑ (x : Fin N) := ∑ j : Fin T.length, ((p₀:ℝ):ℂ)•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V A (T.drop (T.length-j)))ᴴ)
            (turnBy (P.list (n+1) (T.drop (T.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x))
  have hclose (x : Fin N) : ‖Y' x-Yₑ x‖ ≤ (2*ζ+20*t)*B := by
    have h₁ : ((n+1 : ℕ):ℝ)*P.load D^(h+1) ≤ t := by
      have h₀ := (flip_error (y:=1) (A₂:=0) (by linarith) hχ₁ (by linarith) (by positivity) hlam (pow_nonneg hwD (h+1)) d₃).2
      have h₂ := E.error_nonneg D hen
      have h₃ : ((n+1 : ℕ):ℝ) ≤ ((n+1 : ℕ):ℝ)^2 := le_self_pow₀ (by exact_mod_cast Nat.succ_pos n) two_ne_zero
      have h₄ := mul_le_mul_of_nonneg_right h₃ hlam
      linarith
    calc _ ≤ (2*ζ+20*(((n+1 : ℕ):ℝ)*P.load D^(h+1)))*‖Y x‖ := by rw [← mul_assoc]; exact hY' x
      _ ≤ (2*ζ+20*t)*B := by gcongr; exact hYB x
  -- the side of the first sites
  let ω₁ := 24*χ^3*(Real.sqrt (G₁ : ℕ)*(ω+F)+s₁*(B*ε₁))
  let κ₁ := 24*χ^3*(B*ε₁^8)+(2*ζ+20*t)*B
  have hstage := stageSize_mono (A:=A₃) (A':=A₂+A₃) (Λ:=Λ₃) (Λ':=Λ₁+Λ₃) hΛ₃ (by linarith) hA₃ (by linarith) hu ha hϖ₀ hμ ρ g w
  have hpast : ∃ Q, SmallPart (P.short h n D) (E.energy D) β true (fun x : Fin N => s+x+k) G₁ (χ*B) κ₁ ω₁ Y' Q := by
    have hj (j' : Fin T.length) : ∃ Q, SmallPart (P.short h n D) (E.energy D) β true (fun x : Fin N => s+x+k) G₁ (χ*B) (24*χ^3*(B*ε₁^8)) ω₁
        (fun x => turnBy (auxHom Ω (Cfg d (n+1)) (R.sort V A (T.drop (T.length-j')))ᴴ) (turnBy (P.list (n+1) (T.drop (T.length-j')) 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x))) Q := by
      have hs : T.drop (T.length-j') <:+ T := List.drop_suffix _ _
      have hn' : (A++T.drop (T.length-j')).Nodup := List.nodup_append.mpr ⟨hA,hsuf j',fun x hx y hy hxy => hdisj y (hs.subset hy) (hxy ▸ hx)⟩
      obtain ⟨Q,hQ⟩ := htail x₂ E hA hn' hD (fun i hi => (List.mem_append.mp hi).elim (hsubA i) fun h' => hsubT i (hs.subset h')) hX hW hb hϖ len H hN₀ hμ ha hu hP₀ hκ
        (le_trans (by have : A₃*N₀ ≤ (A₂+A₃)*N₀ := by gcongr; linarith
                      gcongr) hNB) hv₁ (num₁.smaller hstage.1 hstage.2)
        (V:=(R.sort V A (T.drop (T.length-j')))ᴴ) (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp (R.sort_unit V fun i hi => hdisj i (hs.subset hi)))
      refine ⟨Q,hQ.mono le_rfl le_rfl le_rfl ?_⟩
      have := num₁.basic.2.2.2.2.2.2.2.1
      have h₀ : 0 ≤ χ := by linarith
      change _ ≤ 24*χ^3*(Real.sqrt (G₁ : ℕ)*(ω+F)+s₁*(B*ε₁))
      gcongr
      exact hstage.2
    choose Q hQ using hj
    exact ⟨_,(SmallPart.average (E.energy_herm D) (fun _ => hp₀) hp₁ hQ).near (E.energy_herm D) hclose⟩
  obtain ⟨Q₁,hQ₁⟩ := hpast
  -- the other side
  have hε₁ := num₁.pos
  have hκ₁ : 0 ≤ κ₁ := by have : 0 ≤ χ := by linarith
                          positivity
  obtain ⟨n₁,n₂⟩ := num₂.flip_numbers (A:=A₁) (b:=|β|) (κ:=κ₁) (t:=t) (by linarith) x₁ hβ x₄ hκ₁ ht (by simp only [κ₁]; linarith)
  have hB₁ := num₂.bound
  have hε := num₂.pos
  have hω₁ : 0 ≤ ω₁ := num₂.wave
  have hvε := num₂.error_le.1
  have hF₁ : (Λ₁)^(2*ρ+(g+3*w)+2)*(u+(A₂+A₃)^(ρ+g+w+1)*(a+2*ϖ*μ)+(4*a+5124*ϖ*μ)+R.weight z D*(4*μ)) ≤ F := by
    simp only [F,stageSize]
    gcongr
    linarith
  have c₀ : 0 ≤ 4*N₀+(P₀+(A₂+A₃)*N₀) := by positivity
  have c₁ : A₁*(4*N₀+(P₀+(A₂+A₃)*N₀)) ≤ χ*B := (mul_le_mul_of_nonneg_right x₁ c₀).trans (hNB.trans (le_mul_of_one_le_left (by linarith) hχ₁))
  have c₃ : A₁*Real.sqrt (R.weight z D) ≤ 1 := (mul_le_mul x₁ (Real.sqrt_le_sqrt d₂) (Real.sqrt_nonneg _) (by linarith)).trans hϖ
  have c₄ : 2*(L.flatten |> fun A => ((T++A).map τ).sum)+A₁*((n+1 : ℕ)^2*(P.load D^(h+1)+R.weight z D^(h+1))) ≤ t := by
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right x₁ ?_) _) d₃
    have := pow_nonneg hwD (h+1)
    positivity
  have c₅ : A₁*(χ*B)*((1/q)^r+t) ≤ ε₂^8 := by
    refine num₂.neglect (c:=χ) (by nlinarith [num₂.basic.2.1,num₂.basic.2.2.1,num₂.basic.2.2.2.1]) ?_
    have h₁ : (1/q)^r+t ≤ v₂ := by simp only [κ₁] at hκ₁; linarith
    calc _ ≤ χ*(χ*B)*v₂ := mul_le_mul (mul_le_mul_of_nonneg_right x₁ (by linarith)) h₁ (by linarith) (by positivity)
      _ = _ := by ring
  obtain ⟨Q₂,hQ₂⟩ := hflip P hD (by simp [hT₀]) (hX _) (hW _) c₃ d₁ E (s:=s) (N:=N) (r:=r) (ρ:=ρ) (g:=g+3*w) (j:=j) (g₀:=G₁) c₄ lr lk ll ls le₁ le₃ lf
    true hε num₂.le_one hB₁ c₁ hκ₁ (by positivity) (by positivity) (by positivity) hω₁ c₀ n₁ c₅ (by simp only [κ₁] at hκ₁; linarith)
    ((pow_le_pow_left₀ hwD d₂ h).trans (by simp only [κ₁] at hκ₁; linarith)) (le_trans (add_le_add_left (add_le_add_right hF₁ _) _) n₂) hZ₂ hQ₁
  refine ⟨Y',⟨fun x => ⟨Z' x,{ hZ₂ x with entry := hN₁, size := hμ₁ }⟩,fun L' hL' x => hfree' x L' hL',fun b => ?_⟩,hclose⟩
  have hχ₀ : 0 ≤ χ := by linarith
  have hG : G₁ ≤ G₂ := Nat.le_add_left _ _
  have hF : 0 ≤ F := num₂.size
  have hsG : 0 ≤ (Real.sqrt (G₂ : ℕ)+Real.sqrt N)*(χ*B*ε₂) := by positivity
  cases b
  · refine ⟨Q₂,hQ₂.mono le_rfl (mul_le_mul_of_nonneg_right x₁ (by linarith)) (mul_le_mul_of_nonneg_right x₁ (by positivity)) ?_⟩
    change A₁*(Real.sqrt (G₂ : ℕ)*(ω₁+_)+_) ≤ χ*(Real.sqrt (G₂ : ℕ)*(ω₁+F)+_)
    gcongr
  · refine ⟨Q₁,hQ₁.mono hG (le_mul_of_one_le_left (by linarith) hχ₁) ?_ ?_⟩
    · have h₁ : κ₁ ≤ ε₂^8 := (by linarith : κ₁ ≤ v₂).trans hvε
      have h₂ : ε₂^8 ≤ χ*B*ε₂^8 := le_mul_of_one_le_left (by positivity) hB₁
      exact (h₁.trans h₂).trans (le_mul_of_one_le_left (by positivity) hχ₁)
    · change ω₁ ≤ χ*(Real.sqrt (G₂ : ℕ)*(ω₁+F)+(Real.sqrt (G₂ : ℕ)+Real.sqrt N)*(χ*B*ε₂))
      have h₁ : ω₁ ≤ Real.sqrt (G₂ : ℕ)*(ω₁+F) := le_trans (by linarith) (le_mul_of_one_le_left (by linarith) num₂.first)
      exact (by linarith : ω₁ ≤ _).trans (le_mul_of_one_le_left (by positivity) hχ₁)

end Kpz.ThermalCorrected
