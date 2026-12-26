import Kpz.ThermalCorrected.StageInduction

/-! The waves of the observables of a stage: a small part on the side of the first sites and the size at one cut give the size of every wave. -/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Whole
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- A small part on the side of the first sites determines the size of the waves, because the rest is orthogonal to the operators of the earlier cuts. -/
theorem SmallPart.whole {T : Steps (Joint α d (n+1))} {E : Joint α d (n+1)} {β : ℝ} (hE : Eᴴ = E) {N s g : ℕ} {P P' κ ω a : ℝ} {Y Q : Fin N → Joint α d (n+1)}
    (h : SmallPart T E β true (fun x : Fin N => s+x) g P κ ω Y Q) (hκ : 0 ≤ κ) (hω : 0 ≤ ω) (ha : 0 ≤ a) (hY : ∀ x, ‖Y x‖ ≤ P') (hY' : ∀ x : Fin N, Y x ∈ box α d (n+1) 0 (s+x+g))
    (hs : ∀ x, thermalNorm E β (Y x) ≤ a) : Waves E β Y (ω+(Real.sqrt (2*g)*(a+ω)+Real.sqrt (N*(κ*(P'+P))))) := by
  rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨x₀⟩⟩
  · intro c _
    rw [univ_eq_empty,sum_empty]
    refine ((thermalNorm_le E β _ hE).trans norm_zero.le).trans ?_
    have : N = 0 := by
      by_contra h₀
      exact hN.false ⟨0,Nat.pos_of_ne_zero h₀⟩
    subst this
    simp
  have hP : 0 ≤ P'+P := add_nonneg ((norm_nonneg _).trans (hY x₀)) ((norm_nonneg _).trans (h.bound x₀))
  have h₁ : Waves E β (fun x => Y x-Q x) (Real.sqrt (2*g)*(a+ω)+Real.sqrt (N*(κ*(P'+P)))) := by
    refine Waves.of_gap hE (mul_nonneg hκ hP) (add_nonneg ha hω) (fun x => ?_) fun x y hxy => ?_
    · rw [sub_eq_add_neg]
      refine (thermalNorm_add E β _ _ hE).trans (add_le_add (hs x) (le_trans (le_of_eq ?_) (h.size x)))
      have k := thermalNorm_smul E β (Q x) hE (-1)
      rwa [norm_neg,norm_one,one_mul,neg_one_smul] at k
    · have k₁ : InSide T true (s+y) (Y x-Q x) := by
        have h₂ : InSide T true (s+x+g) (Y x-Q x) := InSide.sub (b:=true) (hY' x) (h.inside x)
        exact box_mono le_rfl (by omega) h₂
      refine (h.orthogonal y _ k₁).trans (mul_le_mul_of_nonneg_left ?_ hκ)
      exact (norm_sub_le _ _).trans (add_le_add (hY x) (h.bound x))
  have h₂ := h.waves.add hE h₁
  have h₃ : (fun x => Q x+(Y x-Q x)) = Y := funext fun x => by abel
  rwa [h₃] at h₂

end Whole

variable {d m k l : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)
include hη hS

set_option maxHeartbeats 400000 in
/-- The waves of the observables of a stage. The constants do not depend on the rate of the locality. -/
theorem stage_waves {μ₀ : ℝ} (hν : 0 ≤ μ₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {e : ℕ} (hm : 2*((h+2)*e)+1 ≤ m) (hw' : (h+2)*e ≤ k) (he : 1 ≤ e) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀) {z : ℝ}
      {L : List ι} (hL : L.Nodup), L ≠ [] → SingleFrames X₁ X₂ X P z L h C₀ → SingleFrames W₁ W₂ W P z L h C₀ → R.weight z L ≤ 1 → P.load L ≤ 1 →
      ∀ {s N r ρ g g₀ : ℕ} {t σ : ℝ}, 2*(L.map τ).sum+A*((n+1 : ℕ)^2*(P.load L^(h+1)+R.weight z L^(h+1))) ≤ t → 0 ≤ σ → 8*(|β| *t) ≤ σ^2 →
        r+m+2 ≤ ρ → k ≤ ρ → l+(h+2)*e ≤ ρ → ρ+g+(h+2)*e+m ≤ s → L.length*e ≤ s → s+N+k+l+(ρ+g+(h+2)*e+1)+(h+2)*e ≤ n+1 →
        ∀ {N₀ μ a u P₀ B κ ω : ℝ} {O : Fin 2 → Fin 2 → Mat Ω} {Y : Fin N → Joint Ω d (n+1)}, 0 ≤ N₀ → 0 ≤ μ → 0 ≤ u → 0 ≤ P₀ → 0 ≤ κ → 0 ≤ ω →
          (∀ x : Fin N, ∃ Z, CutForm 64 h η ξ S β (R.rotor z L hL) (P.short h n L) (s+x+k-1) r ρ g N₀ μ a u P₀ O Z (Y x)) →
          (∃ Q, SmallPart (P.short h n L) (E.energy L) β true (fun x : Fin N => s+x+k) g₀ B κ ω Y Q) →
          Waves (E.energy L) β Y (ω+(Real.sqrt (2*(g₀+(ρ+g+(h+2)*e+1) : ℕ))*(A^(ρ+g+1)*(μ+u)+σ*(A*(N₀+P₀))+ω)+Real.sqrt (N*(κ*(A*(N₀+P₀)+B))))) := by
  obtain ⟨C₁,hC₁,h₁⟩ := exists_frames X₁ X₂ X h hC₀
  obtain ⟨C₂,hC₂,A₂,hA₂,h₂⟩ := exists_system W₁ W₂ W η h hC₀ hν
  let C := C₁+C₂
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  have hC₁' : C₁ ≤ C := le_add_of_nonneg_right hC₂
  have hC₂' : C₂ ≤ C := le_add_of_nonneg_left hC₁
  obtain ⟨A₁,hA₁,h₃⟩ := cut_sizes X₁ X₂ X 64 h C hη hS β hC (by norm_num) (3+2*‖η.h‖+6*μ₀) hm
  let A := A₁+A₂
  have hA₁' : A₁ ≤ A := le_add_of_nonneg_right hA₂
  have hA₂' : A₂ ≤ A := le_add_of_nonneg_left (by linarith)
  refine ⟨A,hA₁.trans hA₁',fun {Ω ι} _ _ _ {R γ P n τ} E {z L} hL hL₀ hX hW hδ₁ hD {s N r ρ g g₀ t σ} ht hσ hσ' hr hkρ hlρ hs hs₃ hn {N₀ μ a u P₀ B κ ω O Y}
    hN₀ hμ hu hP₀ hκ hω hform hsmall => ?_⟩
  obtain ⟨Q,hQ⟩ := hsmall
  choose Z hZ using hform
  let w := (h+2)*e
  have hδ₀ : 0 ≤ R.weight z L := R.weight_nonneg z L
  have hpos : 0 < R.weight z L := weight_pos R z hL₀
  have hfield : RowField X₁ X₂ X 64 h C (R.rotor z L hL) (P.short h n L) ((h+2)*e) :=
    ⟨(P.listRow (n+1) hL).system _,hpos,hδ₁,fun o ho => (h₁ P hL hX hδ₁ hpos ho).map fun F => F.mono hC₁ hC₁'⟩
  obtain ⟨D⟩ := h₂ P hL hW hδ₁ hpos hD hw' he hl E (s:=s) (N:=N) (by omega) (by omega)
  have ht₁ : 2*(L.map τ).sum+A₂*((n+1 : ℕ)^2*R.weight z L^(h+1)) ≤ t := by
    refine le_trans (add_le_add_right ?_ _) ht
    have k₁ : 0 ≤ P.load L^(h+1) := pow_nonneg (P.load_nonneg L) _
    have k₂ : 0 ≤ R.weight z L^(h+1) := pow_nonneg hδ₀ _
    have k₃ : (0:ℝ) ≤ ((n+1 : ℕ):ℝ)^2 := sq_nonneg _
    exact mul_le_mul hA₂' (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left k₁) k₃) (by positivity) (by linarith)
  have hc (x : Fin N) : s+x+k-1+1 = s+x+k := by omega
  have hsz (x : Fin N) := h₃ hfield (hZ x) hr (by omega) (by have := x.isLt; omega) (D.V_herm x)
    ((D.V_sites x).mono (between_mono (by omega) (by omega))) (D.V_norm x)
  have hNP : 0 ≤ N₀+P₀ := add_nonneg hN₀ hP₀
  have hYn (x : Fin N) : ‖Y x‖ ≤ A*(N₀+P₀) := (hsz x).2.1.trans (mul_le_mul_of_nonneg_right hA₁' hNP)
  have hU := rowMatrix_unit (T:=P.short h n L) 0
  refine SmallPart.whole (T:=P.short h n L) (E.energy_herm L) (s:=s+k) (g:=g₀+(ρ+g+w+1)) (P':=A*(N₀+P₀)) (Q:=Q) ?_ hκ hω (by positivity) hYn (fun x => ?_) fun x => ?_
  · have e₀ : (fun x : Fin N => s+k+(x:ℕ)) = fun x : Fin N => s+x+k := funext fun x => by omega
    rw [e₀]
    exact hQ.mono (Nat.le_add_right _ _) le_rfl le_rfl le_rfl
  · have k₁ := (hsz x).1
    rw [hc x] at k₁
    have k₂ : InSide (P.short h n L) true (s+x+k-1+2+(ρ+g+w)) _ := local_inside hfield.rows (m:=s+x+k-w) (x:=s+x+k) (hi:=s+x+k-1+2+(ρ+g+w)) (lo:=s+x+k-1-(ρ+g+w)) (by omega) (by have := x.isLt; omega) (by omega) (by omega) k₁
      (by have := x.isLt; omega) true
    have hUx := hU (s+x+k)
    have k₃ : turnBy (rowMatrix (P.short h n L) 0 (s+x+k))ᴴ (turnBy (rowMatrix (P.short h n L) 0 (s+x+k)) (Y x)) = Y x := by
      generalize rowMatrix (P.short h n L) 0 (s+x+k) = U at hUx
      rw [turnBy,conjTranspose_conjTranspose]
      exact turn_undo hUx.2 _
    have k₄ : Y x ∈ box Ω d (n+1) 0 (s+x+k-1+2+(ρ+g+w)) := by
      rw [← k₃]
      exact k₂
    exact box_mono le_rfl (by omega) k₄
  · have k₁ := (hsz x).2.2.2.1
    rw [hc x] at k₁
    have k₂ := (size_transport (E.energy_herm L) (cutEnergy_herm η (D.V_herm x)) (hU (s+x+k)).2 (hU (s+x+k)).1 ((D.near x).trans ht₁) hσ hσ' (Y x)).1
    have k₃ : A₁^(ρ+g+1)*(μ+u) ≤ A^(ρ+g+1)*(μ+u) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hA₁' _) (add_nonneg hμ hu)
    exact k₂.trans (add_le_add (k₁.trans k₃) (mul_le_mul_of_nonneg_left (hYn x) hσ))

end Kpz.ThermalCorrected
