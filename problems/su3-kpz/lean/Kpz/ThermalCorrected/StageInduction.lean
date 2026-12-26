import Kpz.ThermalCorrected.StageLevels

/-!
# The observables after a fixed number of stages

The step of the recursion is applied to all blocks of a list, one after another.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The scalar bounds for the step from the level `i` to the next level. -/
theorem level_step {χ B Bm c y s D Z θ A₀ Λ ν ϖ μ t ζ a b : ℝ} {N h ρ w M i F₁ F₂ FL : ℕ} (hχ : 30 ≤ χ) (hB : 1 ≤ B) (hBm : B ≤ Bm) (hc : 2000*χ^8*Bm^2 ≤ c) (hc₁ : 2000 ≤ c)
    (hy : 1 ≤ y) (hs : (1+y)*(1+Real.sqrt N) ≤ s) (hs₀ : 1 ≤ s) (hZ : Z = 2*c*y^2) (hD : D = levelSize Λ A₀ ρ w M ν+s*(c^(3*M+3)*θ)) (hθ : 0 < θ) (hA₀ : 1 ≤ A₀) (hΛ : 1 ≤ Λ)
    (hϖ : 0 ≤ ϖ) (hμ : 0 ≤ μ) (hν : ϖ*μ ≤ ν) (hi : i+1 ≤ M) (hsmall : Z^M*D*c ≤ 1) (ht : 0 ≤ t) (hζ : 0 ≤ ζ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hts : t+a+b ≤ θ^8) (hζθ : ζ ≤ θ^8)
    (hϖh : ϖ^h ≤ θ^8) (hF : F₁ ≤ FL) (hF₁ : 1 ≤ F₁) (hF₂ : F₂ = F₁+(F₁+2*i*FL)) (hG : Real.sqrt ((2*M*FL : ℕ):ℝ) ≤ y) :
    F₂ ≤ 2*(i+1)*FL ∧ (2*ζ+20*t)*B ≤ 22*Bm*θ^8 ∧
    (c^(3*i+1)*θ)^8+t+a+b+ϖ^h ≤ (c^(3*i+1)*θ)^8+2*θ^8 ∧
    24*χ^3*(B*(c*(c^(3*i+1)*θ))^8)+(2*ζ+20*t)*B+t+a+b+ϖ^h ≤ 24*χ^3*(B*(c*(c^(3*i+1)*θ))^8)+(2*ζ+20*t)*B+2*θ^8 ∧
    StageNumbers χ B (c*(c^(3*i+1)*θ)) (Z^i*D) (stageSize Λ A₀ ρ (3*w*i) w (restSize A₀ ρ w M ν i) (5124*5^i*ν) ϖ μ) ((c^(3*i+1)*θ)^8+2*θ^8) s (Real.sqrt (F₁+2*i*FL : ℕ)) (Real.sqrt N) ∧
    StageNumbers χ (χ*B) (c^2*(c^(3*i+1)*θ))
      (24*χ^3*(Real.sqrt (F₁+2*i*FL : ℕ)*(Z^i*D+stageSize Λ A₀ ρ (3*w*i) w (restSize A₀ ρ w M ν i) (5124*5^i*ν) ϖ μ)+s*(B*(c*(c^(3*i+1)*θ)))))
      (stageSize Λ A₀ ρ (3*w*i) w (restSize A₀ ρ w M ν i) (5124*5^i*ν) ϖ μ) (24*χ^3*(B*(c*(c^(3*i+1)*θ))^8)+(2*ζ+20*t)*B+2*θ^8) s (Real.sqrt F₂) (Real.sqrt N) ∧
    stageWave χ B (c*(c^(3*i+1)*θ)) s (c^2*(c^(3*i+1)*θ)) (F₁+2*i*FL : ℕ) F₂ (Z^i*D) (stageSize Λ A₀ ρ (3*w*i) w (restSize A₀ ρ w M ν i) (5124*5^i*ν) ϖ μ) N ≤ Z^(i+1)*D ∧
    χ*(χ*B*(c^2*(c^(3*i+1)*θ))^8) ≤ (c^(3*(i+1)+1)*θ)^8 := by
  have hχ₁ : 1 ≤ χ := by linarith
  have hc₀ : 1 ≤ c := by linarith
  have hZ₁ : 1 ≤ Z := by
    have : 1 ≤ y^2 := one_le_pow₀ hy
    rw [hZ]
    nlinarith
  obtain ⟨z₀,z₁,z₂,z₃,z₄⟩ := level_sizes (ρ:=ρ) (w:=w) hΛ hA₀ hϖ hμ hν hi
  have hlev : 0 ≤ levelSize Λ A₀ ρ w M ν := by unfold levelSize; positivity
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  have hθ₈ : 0 < θ^8 := by positivity
  have hF₀ := (stageSize_mono hΛ le_rfl hA₀ le_rfl z₃ (by positivity : 0 ≤ 5124*5^i*ν) hϖ hμ ρ (3*w*i) w).1
  have hFD : stageSize Λ A₀ ρ (3*w*i) w (restSize A₀ ρ w M ν i) (5124*5^i*ν) ϖ μ ≤ D := z₄.trans (by rw [hD]; exact le_add_of_nonneg_right (by positivity))
  generalize stageSize Λ A₀ ρ (3*w*i) w (restSize A₀ ρ w M ν i) (5124*5^i*ν) ϖ μ = F at hF₀ hFD ⊢
  have hX : 1 ≤ Z^i := one_le_pow₀ hZ₁
  have hc₈ : c ≤ c^8 := le_self_pow₀ hc₀ (by norm_num)
  have hθ' : 0 < c^(3*i+1)*θ := by positivity
  have hθθ : 2000*θ^8 ≤ (c^(3*i+1)*θ)^8 := by
    have h₀ : θ ≤ c^(3*i)*θ := le_mul_of_one_le_left hθ.le (one_le_pow₀ hc₀)
    calc 2000*θ^8 ≤ c^8*θ^8 := mul_le_mul_of_nonneg_right (hc₁.trans hc₈) hθ₈.le
      _ ≤ c^8*(c^(3*i)*θ)^8 := by gcongr
      _ = _ := by ring
  have hnum : LevelNumbers χ B c y s D (Z^i) (c^(3*i+1)*θ) N := by
    refine ⟨hχ,hB,le_trans (by gcongr) hc,hy,hs,hX,hθ',?_,?_⟩
    · have h₁ : c^2*(c^(3*i+1)*θ) ≤ c^(3*M+3)*θ := by
        calc _ = c^(3*i+3)*θ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc₀ (by omega)) hθ.le
      calc _ ≤ s*(c^(3*M+3)*θ) := by gcongr
        _ ≤ D := by rw [hD]; exact le_add_of_nonneg_left hlev
    · calc c*(2*c*y^2*Z^i*D) = Z^(i+1)*D*c := by rw [← hZ]; ring
        _ ≤ Z^M*D*c := by
          have := pow_le_pow_right₀ hZ₁ hi
          gcongr
        _ ≤ 1 := hsmall
  have hroot {a : ℕ} (h₁ : 1 ≤ a) (h₂ : a ≤ 2*M*FL) : 1 ≤ Real.sqrt (a:ℝ) ∧ Real.sqrt (a:ℝ) ≤ y :=
    ⟨Real.one_le_sqrt.mpr (by exact_mod_cast h₁),(Real.sqrt_le_sqrt (by exact_mod_cast h₂)).trans hG⟩
  have hG₂ : F₂ ≤ 2*(i+1)*FL := by
    have : 2*(i+1)*FL = FL+(FL+2*i*FL) := by ring
    omega
  have hG₂M : F₂ ≤ 2*M*FL := hG₂.trans (by gcongr)
  obtain ⟨g₁,g₁'⟩ := hroot (a:=F₁+2*i*FL) (by omega) (by omega)
  obtain ⟨g₂,g₂'⟩ := hroot (a:=F₂) (by omega) hG₂M
  have hω : 0 ≤ Z^i*D := by positivity
  have hϖ₀ : 0 ≤ ϖ^h := pow_nonneg hϖ h
  have ht' : t ≤ θ^8 := by linarith
  have hζB : (2*ζ+20*t)*B ≤ 22*(B*θ^8) := by
    calc _ ≤ (2*θ^8+20*θ^8)*B := by gcongr
      _ = _ := by ring
  have hBθ : θ^8 ≤ B*θ^8 := le_mul_of_one_le_left hθ₈.le hB
  have hB' : B*(2000*θ^8) ≤ B*(c^(3*i+1)*θ)^8 := mul_le_mul_of_nonneg_left hθθ (by linarith)
  obtain ⟨n₁,n₂⟩ := hnum.next (ω:=Z^i*D) (F:=F) (G₁:=(F₁+2*i*FL : ℕ)) (G₂:=(F₂:ℕ)) hω le_rfl hF₀ hFD g₁' g₂'
  refine ⟨hG₂,hζB.trans ?_,by linarith,by linarith,hnum.first hω le_rfl hF₀ hFD (by positivity) (by linarith) g₁ g₁',
    hnum.second hω le_rfl hF₀ hFD (by positivity) (by linarith) g₁ g₁' g₂ g₂',n₁.trans_eq ?_,n₂.trans_eq ?_⟩
  · rw [← mul_assoc]; gcongr
  · rw [← hZ]; ring
  · ring

section Levels
variable {d m k l : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ) (p : Sensor S₁ S₂)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)

/-- The inputs for all levels of a list of blocks. -/
structure LevelInputs {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} (P : RegisterRows R d e γ) (n : ℕ) (τ : ι → ℝ) (z : ℝ) (V : Network HalfSpin.rows)
    (O₀ : Mat (Cfg 2 1)) (h ρ k s N : ℕ) (χ N₀ ν t ζ : ℝ) (ϖ μ : ℕ → ℝ) (L : List (List ι)) : Prop where
  nonempty : ∀ T ∈ L, T ≠ []
  lists : ∀ T L', T :: L' <:+ L → ListBounds P n τ z h χ (ϖ L'.length) t (T++L'.flatten)
  weight : ∀ i < L.length, 0 ≤ ϖ i ∧ χ*Real.sqrt (ϖ i) ≤ 1 ∧ ϖ i*μ i ≤ ν
  entry : ∀ L', L' <:+ L → ∀ i l, ‖R.amplitude V O₀ L' i l‖ ≤ N₀
  size : ∀ L', L' <:+ L → ∀ i l, normalizedHS (R.amplitude V O₀ L' i l) ≤ μ L'.length
  exchange : ∀ T L', T :: L' <:+ L → ∀ T', T' <:+ T → ∀ x : Fin N,
    Exchanged (R.sort V L'.flatten T') (P.list (n+1) L'.flatten 0 (s+x+k-1-ρ) : Joint Ω d (n+1)) (P.list (n+1) T' 0 (s+x+k-1-ρ) : Joint Ω d (n+1)) ζ

theorem LevelInputs.tail {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} {z : ℝ} {V : Network HalfSpin.rows}
    {O₀ : Mat (Cfg 2 1)} {h ρ k s N : ℕ} {χ N₀ ν t ζ : ℝ} {ϖ μ : ℕ → ℝ} {T : List ι} {L : List (List ι)} (H : LevelInputs P n τ z V O₀ h ρ k s N χ N₀ ν t ζ ϖ μ (T::L)) :
    LevelInputs P n τ z V O₀ h ρ k s N χ N₀ ν t ζ ϖ μ L :=
  have hs : L <:+ T::L := List.suffix_cons T L
  ⟨fun T' h' => H.nonempty T' (List.mem_cons_of_mem T h'),fun T' L' h' => H.lists T' L' (h'.trans hs),fun i hi => H.weight i (hi.trans (Nat.lt_succ_self _)),
    fun L' h' => H.entry L' (h'.trans hs),fun L' h' => H.size L' (h'.trans hs),fun T' L' h' => H.exchange T' L' (h'.trans hs)⟩

include hη hS

set_option maxHeartbeats 1000000 in
/-- The observables after a fixed number of stages. -/
theorem stage_levels {μ₀ : ℝ} (hν : 0 ≤ μ₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hh : 1 ≤ h) {e : ℕ} (hm : 2*((h+2)*e)+1 ≤ m) (hw : (h+2)*e ≤ l) (hw' : (h+2)*e ≤ k) (hp : Inner p (l-(h+2)*e)) (he : 1 ≤ e) (hl : 1 ≤ l) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {q : ℝ}, 2 ≤ q → ∃ χ : ℝ, 30 ≤ χ ∧ ∀ (M : ℕ) {N₀ : ℝ}, 0 ≤ N₀ → ∃ Bm : ℝ, 1 ≤ Bm ∧ ∃ c : ℝ, 1 ≤ c ∧
      ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀) {z : ℝ}
        {V : Network HalfSpin.rows}, V.u = z⁻¹ → ∀ (O₀ : Mat (Cfg 2 1)), (∀ i l, ‖O₀ i l‖ ≤ N₀) →
        (∀ L, SingleFrames X₁ X₂ X P z L h C₀) → (∀ L, SingleFrames W₁ W₂ W P z L h C₀) → ∀ {s N r ρ j : ℕ} {ν t ζ θ y s₁ : ℝ} {ϖ μ : ℕ → ℝ}, 0 ≤ ν → 0 ≤ t → 0 ≤ ζ → 0 < θ →
          t+(1/q)^r+(1/q)^j ≤ θ^8 → ζ ≤ θ^8 → 1 ≤ y → (1+y)*(1+Real.sqrt N) ≤ s₁ →
          Real.sqrt ((2*M*flipLength k l ((h+2)*e) ρ (3*((h+2)*e)*M) j : ℕ):ℝ) ≤ y → 1 ≤ k →
          (2*c*y^2)^M*(levelSize Λ A₀ ρ ((h+2)*e) M ν+s₁*(c^(3*M+3)*θ))*c ≤ 1 →
          ∀ {L : List (List ι)} (hL : L.flatten.Nodup), L.length ≤ M → (∀ i < L.length, ϖ i^h ≤ θ^8) → LevelInputs P n τ z V O₀ h ρ k s N χ N₀ ν t ζ ϖ μ L →
            Lengths h e m k l ((h+2)*e) n s N r ρ (3*((h+2)*e)*M) j L.flatten.length →
            ∃ Y : Fin N → Joint Ω d (n+1), Stage ξ S β E z h r ρ k s L.flatten hL (3*((h+2)*e)*L.length) (2*L.length*flipLength k l ((h+2)*e) ρ (3*((h+2)*e)*M) j)
                N₀ (μ L.length) (5124*5^L.length*ν) (restSize A₀ ρ ((h+2)*e) M ν L.length) (L.length*(A₀*N₀)) Bm ((c^(3*L.length+1)*θ)^8)
                ((2*c*y^2)^L.length*(levelSize Λ A₀ ρ ((h+2)*e) M ν+s₁*(c^(3*M+3)*θ))) (R.amplitude V O₀ L) Y ∧
              ∀ x : Fin N, ‖Y x-exactAverage η ξ S β P V O₀ n r (s+x+k-1) L‖ ≤ L.length*(22*Bm*θ^8) := by
  obtain ⟨A₀,hA₀,Λ,hΛ,hstep⟩ := stage_step X₁ X₂ X W₁ W₂ W h p hη hS β hν hC₀ hh hm hw hw' hp he hl
  refine ⟨A₀,hA₀,Λ,hΛ,fun {q} hq => ?_⟩
  obtain ⟨χ,hχ,hstep⟩ := hstep hq
  obtain ⟨C₁,hC₁,hbase⟩ := stage_base μ₀ hη β hh he hq
  refine ⟨χ,hχ,fun M {N₀} hN₀ => ?_⟩
  have hχ₁ : 1 ≤ χ := by linarith
  obtain ⟨Bs,hBs,hBs₁,hBs₂,hBsχ⟩ : ∃ Bs : ℕ → ℝ, (∀ i, i ≤ M → χ*(4*N₀+(i+1)*(A₀*N₀)) ≤ Bs i) ∧ (∀ i, 1 ≤ Bs i) ∧ (∀ i j, i ≤ j → Bs i ≤ Bs j) ∧ ∀ i, χ*(χ*Bs i) = Bs (i+1) := by
    have hB₀ : 0 ≤ χ*(4*N₀+(M+1)*(A₀*N₀)) := by positivity
    refine ⟨fun i => χ^(2*i)*(χ*(4*N₀+(M+1)*(A₀*N₀))+1),fun i hi => ?_,fun i => ?_,fun i j h => ?_,fun i => by ring⟩
    · have h₁ : χ*(4*N₀+(i+1)*(A₀*N₀)) ≤ χ*(4*N₀+(M+1)*(A₀*N₀)) := by gcongr
      exact (by linarith : _ ≤ χ*(4*N₀+(M+1)*(A₀*N₀))+1).trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hχ₁))
    · exact (by linarith : 1 ≤ χ*(4*N₀+(M+1)*(A₀*N₀))+1).trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hχ₁))
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hχ₁ (by omega)) (by linarith)
  have hBM := hBs₁ M
  obtain ⟨c,hc₂,hcC⟩ : ∃ c, 2000*χ^8*Bs M^2 ≤ c ∧ C₁*N₀ ≤ c :=
    ⟨2000*χ^8*Bs M^2+C₁*N₀,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩
  have hc₃ : 2000 ≤ c := by
    have h₁ : 1 ≤ χ^8 := one_le_pow₀ hχ₁
    have h₂ : 1 ≤ Bs M^2 := one_le_pow₀ hBM
    exact le_trans (by nlinarith) hc₂
  have hc : 1 ≤ c := by linarith
  refine ⟨Bs M,hBM,c,hc,fun {Ω ι} _ _ _ {R γ P n τ} E {z V} hV O₀ hO₀ hX hW {s N r ρ j ν t ζ θ y s₁ ϖ μ} hν ht hζ hθ htiny hζθ hy hs₁ hG hk hsmall {L} => ?_⟩
  intro hL hLM hϖh H len
  obtain ⟨w,hw₀⟩ : ∃ w, w = (h+2)*e := ⟨_,rfl⟩
  rw [← hw₀] at hG hsmall len ⊢
  obtain ⟨FL,hFL⟩ : ∃ FL, FL = flipLength k l w ρ (3*w*M) j := ⟨_,rfl⟩
  rw [← hFL] at hG ⊢
  obtain ⟨D,hD⟩ : ∃ D, D = levelSize Λ A₀ ρ w M ν+s₁*(c^(3*M+3)*θ) := ⟨_,rfl⟩
  rw [← hD] at hsmall ⊢
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = 2*c*y^2 := ⟨_,rfl⟩
  rw [← hZ] at hsmall ⊢
  have hs₀ : 1 ≤ s₁ := le_trans (by have := Real.sqrt_nonneg (N:ℝ); nlinarith) hs₁
  have hZ₀ : 0 ≤ Z := by rw [hZ]; positivity
  have hD₀ : 0 ≤ D := by rw [hD]; unfold levelSize; positivity
  have hθ₈ : 0 < θ^8 := by positivity
  have hq₀ : 0 ≤ 1/q := by have : 0 < q := by linarith
                           positivity
  have hqr : 0 ≤ (1/q)^r := pow_nonneg hq₀ _
  have hqj : 0 ≤ (1/q)^j := pow_nonneg hq₀ _
  suffices ∃ Y : Fin N → Joint Ω d (n+1), Stage ξ S β E z h r ρ k s L.flatten hL (3*w*L.length) (2*L.length*FL)
                N₀ (μ L.length) (5124*5^L.length*ν) (restSize A₀ ρ w M ν L.length) (L.length*(A₀*N₀)) (Bs L.length) ((c^(3*L.length+1)*θ)^8)
                (Z^L.length*D) (R.amplitude V O₀ L) Y ∧
              ∀ x : Fin N, ‖Y x-exactAverage η ξ S β P V O₀ n r (s+x+k-1) L‖ ≤ L.length*(22*Bs M*θ^8) by
    obtain ⟨Y,hY,hY'⟩ := this
    exact ⟨Y,hY.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (hBs₂ _ _ hLM) le_rfl le_rfl,hY'⟩
  induction L with
  | nil =>
    have h₁ := hbase E z V O₀ hO₀ ht (N:=N) hk len.ends (ρ:=ρ) (s:=s) (r:=r) (by have := len.finish; omega)
    have h₂ : Stage ξ S β E z h r ρ k s [] hL 0 0 N₀ (μ 0) 0 0 0 1 (C₁*N₀*((1/q)^r+t)) 0 (R.amplitude V O₀ []) fun x : Fin N => carried (R.amplitude V O₀ []) (cutFlow η ξ S β Ω n (s+x+k-1) r) :=
      ⟨fun x => let ⟨Z,hZ⟩ := h₁.form x; ⟨Z,{ hZ with size := H.size [] List.nil_suffix }⟩,h₁.free,h₁.small⟩
    refine ⟨_,h₂.mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl (by positivity) (by simp [restSize]) (by simp) (hBs₁ 0) ?_ (by positivity),fun x => ?_⟩
    · have h₂ : (1/q)^r+t ≤ θ^8 := by linarith
      calc _ ≤ C₁*N₀*θ^8 := by gcongr
        _ ≤ c^8*θ^8 := mul_le_mul_of_nonneg_right (hcC.trans (le_self_pow₀ hc (by norm_num))) hθ₈.le
        _ = _ := by simp only [List.length_nil]; ring
    · simp [exactAverage]
  | cons T L ih =>
    have hL' : (T++L.flatten).Nodup := hL
    obtain ⟨-,hA,hTA⟩ := List.nodup_append.mp hL'
    have hTA' : ∀ i ∈ T, i ∉ L.flatten := fun i hi h' => hTA i hi i h' rfl
    have hiM : L.length+1 ≤ M := hLM
    have hflat : (T::L).flatten.length = T.length+L.flatten.length := by rw [List.flatten_cons,List.length_append]
    obtain ⟨Y,hY,hYe⟩ := ih hA (by omega) (fun i hi => hϖh i (hi.trans (Nat.lt_succ_self _))) H.tail (len.mono le_rfl (by omega))
    have hsuf : T::L <:+ T::L := List.suffix_refl _
    have hT₀ : T ≠ [] := H.nonempty T List.mem_cons_self
    obtain ⟨hϖ₀,hϖ₁,hϖμ⟩ := H.weight L.length (Nat.lt_succ_self _)
    have hμ : 0 ≤ μ L.length := (normalizedHS_nonneg _).trans (H.size L (List.suffix_cons T L) 0 0)
    have hϖi : ϖ L.length^h ≤ θ^8 := hϖh _ (Nat.lt_succ_self _)
    have hgg : 3*w*L.length+3*w ≤ 3*w*M := by nlinarith
    have hfl : flipLength k l w ρ (3*w*L.length+3*w) j ≤ FL := by rw [hFL]; exact flipLength_mono hgg
    have hfl₁ : 1 ≤ flipLength k l w ρ (3*w*L.length+3*w) j := by unfold flipLength; omega
    obtain ⟨m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈⟩ := level_step (h:=h) hχ (hBs₁ L.length) (hBs₂ L.length M (by omega)) hc₂ hc₃ hy hs₁ hs₀ hZ hD hθ hA₀ hΛ hϖ₀ hμ hϖμ hiM hsmall ht hζ hqr hqj htiny hζθ hϖi
      hfl hfl₁ rfl hG
    have hν₀ : 0 ≤ 5124*5^L.length*ν := by positivity
    obtain ⟨-,z₁,z₂,z₃,-⟩ := level_sizes (Λ:=Λ) (ρ:=ρ) (w:=w) hΛ hA₀ hϖ₀ hμ hϖμ hiM
    have hBi : χ*(4*N₀+(L.length*(A₀*N₀)+A₀*N₀)) ≤ Bs L.length := le_of_eq_of_le (by ring) (hBs L.length (by omega))
    subst hw₀
    obtain ⟨Y',hY',hYc⟩ := hstep le_rfl E hV O₀ (T:=T) (L:=L) hA hL' hT₀ hX hW (H.lists T L hsuf) hϖ₁
      (len.mono (show 3*((h+2)*e)*L.length ≤ 3*((h+2)*e)*M by omega) (by rw [List.length_append]; omega)) hY hN₀ hμ hν₀ z₃ (by positivity)
      (by positivity) hζ hBi (H.exchange T L hsuf) m₃ m₄ m₅ m₆ (H.entry (T::L) hsuf) (H.size (T::L) hsuf)
    refine ⟨Y',hY'.mono (le_of_eq ?_) m₁ le_rfl le_rfl z₁ z₂ (le_of_eq ?_) (hBsχ _).le m₈ m₇,fun x => ?_⟩
    · simp only [List.length_cons]; ring
    · simp only [List.length_cons]; push_cast; ring
    · have k₁ := (hYc x).trans m₂
      have k₂ := average_turn_bound (P:=P) hT₀ V hTA' (hYe x)
      rw [exactAverage]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add k₁ k₂).trans_eq ?_)
      simp only [List.length_cons]; push_cast; ring

end Levels
end Kpz.ThermalCorrected
