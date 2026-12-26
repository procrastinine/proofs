import Kpz.ThermalCorrected.BlockStep
import Kpz.ThermalCorrected.ListWave

/-!
# One stage of the recursion over the blocks of registers

The observables at the cuts have a small part on both sides of the cuts. This property passes to the average over one more block of registers. For every number of
registers that are used, the new registers are inserted on the side of the last sites, the small part moves to the side of the first sites, and there the order of the
registers can be restored.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Arithmetic

/-- The numbers of one stage. All constants are at most `χ`. The sum of the negligible quantities is `v`. -/
structure StageNumbers (χ B ε ω F v s x y : ℝ) : Prop where
  large : 30 ≤ χ
  bound : 1 ≤ B
  pos : 0 < ε
  le_one : ε ≤ 1
  wave : 0 ≤ ω
  size : 0 ≤ F
  error : 0 ≤ v
  first : 1 ≤ x
  second : 0 ≤ y
  pair : (1+x)*(1+y) ≤ s
  negligible : 24*χ^3*(B*v) ≤ ε^8
  fits : 24*χ^3*(ω+F) ≤ B
  small : 24*χ^3*(s*ε) ≤ 1

namespace StageNumbers
variable {χ B ε ω F v s x y : ℝ} (H : StageNumbers χ B ε ω F v s x y)
include H

theorem basic : 1 ≤ χ ∧ 1 ≤ χ^2 ∧ χ ≤ χ^2 ∧ χ^2 ≤ χ^3 ∧ 0 < ε^8 ∧ ε^8 ≤ ε^4 ∧ ε^4 ≤ ε ∧ x ≤ s ∧ y ≤ s ∧ x*y ≤ s ∧ 1 ≤ s := by
  have h₁ : 1 ≤ χ := by linarith [H.large]
  have h₂ : χ ≤ χ^2 := by nlinarith
  have hx := H.first
  have hy := H.second
  have hp := H.pair
  have hxy : 0 ≤ x*y := by positivity
  have e₁ : (1+x)*(1+y) = 1+x+y+x*y := by ring
  refine ⟨h₁,h₁.trans h₂,h₂,by nlinarith,pow_pos H.pos 8,pow_le_pow_of_le_one H.pos.le H.le_one (by omega),?_,?_,?_,?_,?_⟩
  · simpa using pow_le_pow_of_le_one H.pos.le H.le_one (show 1 ≤ 4 by omega)
  all_goals linarith

/-- A negligible quantity with a constant. -/
theorem neglect {c z : ℝ} (hc : c ≤ 24*χ^3) (hz : z ≤ c*(B*v)) : z ≤ ε^8 := by
  have h₁ : 0 ≤ B*v := mul_nonneg (by linarith [H.bound]) H.error
  exact hz.trans ((mul_le_mul_of_nonneg_right hc h₁).trans H.negligible)

theorem error_le : v ≤ ε^8 ∧ B*v ≤ ε^8 := by
  obtain ⟨h₁,h₂,h₃,h₄,-⟩ := H.basic
  have hB := H.bound
  have hv := H.error
  have h₅ : v ≤ B*v := le_mul_of_one_le_left hv hB
  have h₆ : B*v ≤ ε^8 := H.neglect (c:=1) (by nlinarith) (by linarith)
  exact ⟨h₅.trans h₆,h₆⟩

/-- The numbers after the insertion of registers. -/
theorem insert_numbers {c b κ t q : ℝ} (hc : 0 ≤ c) (hc' : c ≤ χ) (hb : 0 ≤ b) (hb' : 16*b ≤ χ) (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hq : 0 ≤ q) (hv : κ+t+q ≤ v) :
    8*(b*t) ≤ (ε^4)^2 ∧ c*(κ+(16*(b*t)+q+t)*(2*B))+16*t*B+16*(b*t)*B ≤ ε^8 := by
  obtain ⟨h₁,h₂,h₃,h₄,-⟩ := H.basic
  have hB := H.bound
  have hV : 0 ≤ B*v := mul_nonneg (by linarith) H.error
  have k₁ : κ ≤ B*v := (by linarith : κ ≤ v).trans (le_mul_of_one_le_left H.error hB)
  have k₂ : t*B ≤ B*v := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k₃ : q*B ≤ B*v := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hbt : 16*(b*t) ≤ χ*t := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb' ht
  constructor
  · refine H.neglect (c:=χ) (by nlinarith) ?_ |>.trans_eq (by ring)
    have : χ*t ≤ χ*(B*v) := mul_le_mul_of_nonneg_left ((by linarith : t ≤ v).trans (le_mul_of_one_le_left H.error hB)) (by linarith)
    have h0 : 0 ≤ b*t := mul_nonneg hb ht
    linarith
  · refine H.neglect (c:=2*χ^2+6*χ+16) (by nlinarith) ?_
    have e₁ : 16*(b*t)*B ≤ χ*(B*v) := by
      calc _ ≤ χ*t*B := mul_le_mul_of_nonneg_right hbt (by linarith)
        _ = χ*(t*B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left k₂ (by linarith)
    have e₂ : κ+(16*(b*t)+q+t)*(2*B) ≤ (2*χ+5)*(B*v) := by
      calc _ = κ+2*(16*(b*t)*B)+2*(q*B)+2*(t*B) := by ring
        _ ≤ (2*χ+5)*(B*v) := by linarith
    have e₃ : 0 ≤ (2*χ+5)*(B*v) := by positivity
    have e₄ : c*(κ+(16*(b*t)+q+t)*(2*B)) ≤ χ*((2*χ+5)*(B*v)) := (mul_le_mul_of_nonneg_left e₂ hc).trans (mul_le_mul_of_nonneg_right hc' e₃)
    calc _ ≤ χ*((2*χ+5)*(B*v))+16*(B*v)+χ*(B*v) := by linarith
      _ = _ := by ring

/-- The size of the small part after the insertion of registers. -/
theorem insert_wave {c A : ℝ} (hc : 0 ≤ c) (hc' : c ≤ χ) (hA : 0 ≤ A) (hA' : A ≤ χ) :
    c*(ω+2*ε^4*(y*B)) ≤ χ*ω+2*χ*(ε*(y*B)) ∧ c*(ω+2*ε^4*(y*B))+F+A*(B*ε^4) ≤ B := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := H.basic
  have hB := H.bound
  have hy := H.second
  have hω := H.wave
  have hF := H.size
  have hε := H.pos
  have hyB : 0 ≤ y*B := by positivity
  have k₁ : c*(ω+2*ε^4*(y*B)) ≤ χ*ω+2*χ*(ε*(y*B)) := by
    calc _ ≤ χ*(ω+2*ε*(y*B)) := by gcongr
      _ = _ := by ring
  refine ⟨k₁,?_⟩
  have k₂ : 24*χ*(ω+F) ≤ B := (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)).trans H.fits
  have k₃ : 24*χ*(s*ε) ≤ 1 := (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)).trans H.small
  have k₄ : χ*(ε*(y*B)) ≤ χ*(s*ε)*B := by
    calc _ = χ*(y*ε)*B := by ring
      _ ≤ _ := by gcongr
  have k₅ : A*(B*ε^4) ≤ χ*(s*ε)*B := by
    calc _ ≤ χ*(B*ε) := by gcongr
      _ = χ*(1*ε)*B := by ring
      _ ≤ _ := by gcongr
  have k₆ : 24*(χ*(s*ε)*B) ≤ B := by
    calc _ = 24*χ*(s*ε)*B := by ring
      _ ≤ 1*B := mul_le_mul_of_nonneg_right k₃ (by linarith)
      _ = B := one_mul B
  have k₇ : χ*ω+F ≤ χ*(ω+F) := by nlinarith
  have k₈ : 0 ≤ χ*(ω+F) := by positivity
  have k₉ : 0 ≤ χ*(s*ε)*B := by positivity
  have k₁₀ : 24*(χ*(ω+F)) ≤ B := by linarith
  linarith

/-- The numbers after the small part has moved to the other side and the order of the registers is restored. -/
theorem relist_numbers {c c' A b κ t q κ₀ ω₀ B₀ : ℝ} (hc : 0 ≤ c) (hc' : c ≤ χ) (hA : 0 ≤ A) (hA' : A ≤ χ) (hd : 0 ≤ c') (hd' : c' ≤ χ) (hb : 0 ≤ b) (hb' : 16*b ≤ χ) (hκ : 0 ≤ κ)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hv : κ+t+q ≤ v) (hκ₀ : κ₀ ≤ A*(B*ε^8)+16*t*B) (hB₀ : B₀ ≤ χ*B) (hB₁ : 0 ≤ B₀)
    (hω₀ : ω₀ ≤ A*(x*(c*(ω+2*ε^4*(y*B))+F)+(x+y)*(B*ε))) :
    c'*(κ₀+(16*(b*t)+q)*(2*B₀)) ≤ 24*χ^3*(B*ε^8) ∧ c'*(ω₀+2*ε^4*(y*B₀)) ≤ 24*χ^3*(x*(ω+F)+s*(B*ε)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := H.basic
  obtain ⟨hv₁,hv₂⟩ := H.error_le
  have hB := H.bound
  have hy := H.second
  have hx := H.first
  have hω := H.wave
  have hF := H.size
  have hε := H.pos
  have k₂ : t*B ≤ B*ε^8 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k₃ : q*B ≤ B*ε^8 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hW : 0 ≤ B*ε^8 := by positivity
  constructor
  · have e₁ : 16*(b*t)+q ≤ χ*t+q := by
      have : 16*(b*t) ≤ χ*t := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb' ht
      linarith
    have e₂ : (16*(b*t)+q)*(2*B₀) ≤ (χ*t+q)*(2*(χ*B)) := by gcongr
    have e₃ : (χ*t+q)*(2*(χ*B)) ≤ (2*χ^2+2*χ)*(B*ε^8) := by
      calc _ = 2*χ^2*(t*B)+2*χ*(q*B) := by ring
        _ ≤ 2*χ^2*(B*ε^8)+2*χ*(B*ε^8) := by gcongr
        _ = _ := by ring
    have e₄ : κ₀ ≤ (χ+16)*(B*ε^8) := by
      have : A*(B*ε^8) ≤ χ*(B*ε^8) := mul_le_mul_of_nonneg_right hA' hW
      linarith
    have e₅ : κ₀+(16*(b*t)+q)*(2*B₀) ≤ (2*χ^2+3*χ+16)*(B*ε^8) := by
      calc _ ≤ (χ+16)*(B*ε^8)+(2*χ^2+2*χ)*(B*ε^8) := by linarith
        _ = _ := by ring
    calc _ ≤ c'*((2*χ^2+3*χ+16)*(B*ε^8)) := mul_le_mul_of_nonneg_left e₅ hd
      _ ≤ χ*((2*χ^2+3*χ+16)*(B*ε^8)) := mul_le_mul_of_nonneg_right hd' (by positivity)
      _ = (χ*(2*χ^2+3*χ+16))*(B*ε^8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hW
  · have hZ : 0 ≤ s*(B*ε) := by positivity
    have f₁ := (H.insert_wave hc hc' hA hA').1
    have f₂ : x*(c*(ω+2*ε^4*(y*B))+F) ≤ χ*(x*(ω+F))+2*χ*(s*(B*ε)) := by
      calc _ ≤ x*(χ*ω+2*χ*(ε*(y*B))+χ*F) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have : F ≤ χ*F := le_mul_of_one_le_left hF h₁
            linarith
        _ = χ*(x*(ω+F))+2*χ*((x*y)*(B*ε)) := by ring
        _ ≤ _ := by gcongr
    have f₃ : (x+y)*(B*ε) ≤ 2*(s*(B*ε)) := by
      calc _ ≤ (s+s)*(B*ε) := by gcongr
        _ = _ := by ring
    have f₄ : 0 ≤ x*(ω+F) := by positivity
    have f₅ : ω₀ ≤ χ^2*(x*(ω+F))+(2*χ^2+2*χ)*(s*(B*ε)) := by
      calc ω₀ ≤ A*(χ*(x*(ω+F))+2*χ*(s*(B*ε))+2*(s*(B*ε))) := hω₀.trans (mul_le_mul_of_nonneg_left (add_le_add f₂ f₃) hA)
        _ ≤ χ*(χ*(x*(ω+F))+2*χ*(s*(B*ε))+2*(s*(B*ε))) := mul_le_mul_of_nonneg_right hA' (by positivity)
        _ = _ := by ring
    have f₆ : 2*ε^4*(y*B₀) ≤ 2*χ*(s*(B*ε)) := by
      calc _ ≤ 2*ε*(s*(χ*B)) := by gcongr
        _ = _ := by ring
    have f₇ : ω₀+2*ε^4*(y*B₀) ≤ χ^2*(x*(ω+F))+(2*χ^2+4*χ)*(s*(B*ε)) := by
      calc _ ≤ _ := add_le_add f₅ f₆
        _ = _ := by ring
    calc _ ≤ c'*(χ^2*(x*(ω+F))+(2*χ^2+4*χ)*(s*(B*ε))) := mul_le_mul_of_nonneg_left f₇ hd
      _ ≤ χ*(χ^2*(x*(ω+F))+(2*χ^2+4*χ)*(s*(B*ε))) := mul_le_mul_of_nonneg_right hd' (by positivity)
      _ = χ^3*(x*(ω+F))+(χ*(2*χ^2+4*χ))*(s*(B*ε)) := by ring
      _ ≤ 24*χ^3*(x*(ω+F))+24*χ^3*(s*(B*ε)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) f₄) (mul_le_mul_of_nonneg_right (by nlinarith) hZ)
      _ = _ := by ring

end StageNumbers
end Arithmetic

section State
variable {d : ℕ} [NeZero d] {η : Bond d} (ξ : Bond d) (S : Cartesian (One d)) (β : ℝ)

/-- The observables at the cuts after the average over the blocks of a list, with a small part on both sides of the cuts. -/
structure Stage {μ₀ : ℝ} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀)
    (z : ℝ) (h r ρ k s : ℕ) (L : List ι) (hL : L.Nodup) {N : ℕ} (g g₀ : ℕ) (N₀ μ a u P₀ B κ ω : ℝ) (O : Fin 2 → Fin 2 → Mat Ω) (Y : Fin N → Joint Ω d (n+1)) : Prop where
  form : ∀ x : Fin N, ∃ Z, CutForm 64 h η ξ S β (R.rotor z L hL) (P.short h n L) (s+x+k-1) r ρ g N₀ μ a u P₀ O Z (Y x)
  free : ∀ L' : List ι, (∀ i ∈ L', i ∉ L) → ∀ x, (∀ i l, O i l ∈ R.commutant L') ∧ R.Free L' (Y x)
  small : ∀ b, ∃ Q, SmallPart (P.short h n L) (E.energy L) β b (fun x : Fin N => s+x+k) g₀ B κ ω Y Q

/-- The size of the inputs of the wave estimate after one more block. -/
def stageSize (Λ A₀ : ℝ) (ρ g w : ℕ) (u a ϖ μ : ℝ) : ℝ := Λ^(2*ρ+(g+3*w)+2)*(u+A₀^(ρ+g+w+1)*(a+2*ϖ*μ)+(4*a+5124*ϖ*μ)+ϖ*(4*μ))

/-- The bounds for all sublists of the registers. -/
structure ListBounds {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} (P : RegisterRows R d e γ) (n : ℕ) (τ : ι → ℝ) (z : ℝ) (h : ℕ) (χ ϖ t : ℝ)
    (D : List ι) : Prop where
  bound : ∀ L : List ι, L.Nodup → (∀ i ∈ L, i ∈ D) → P.load L ≤ 1 ∧ R.weight z L ≤ ϖ ∧ 2*(L.map τ).sum+χ*((n+1 : ℕ)^2*(P.load L^(h+1)+R.weight z L^(h+1))) ≤ t

end State

section Size
variable {d : ℕ} [NeZero d] {η ξ : Bond d} {S : Cartesian (One d)} {β K : ℝ} {h : ℕ}

/-- The norm of an observable with a given form. -/
theorem cutform_norm {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d (n+1))} {c r ρ g : ℕ} {N μ a e P B : ℝ}
    {O : Fin 2 → Fin 2 → Mat α} {E Y : Joint α d (n+1)} (H : CutForm K h η ξ S β G T c r ρ g N μ a e P O E Y)
    (hB : ∀ i l, ‖cutFlow η ξ S β α n c r i l‖ ≤ B ∧ cutFlow η ξ S β α n c r i l ∈ box α d (n+1) (c-(r+1)) (c+2+r+1)) : ‖Y‖ ≤ 4*(N*B)+P := by
  have h₁ : ‖turnBy (rowMatrix T 0 (c-ρ)) Y‖ = ‖Y‖ := turnBy_norm_eq (rowMatrix_unit (T:=T) 0 (c-ρ)).2 Y
  rw [← h₁,H.form]
  exact (norm_add_le _ _).trans (add_le_add (carried_norm H.entry fun i l => (hB i l).1) H.bound)

end Size

section Tail
variable {d m k l : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ) (p : Sensor S₁ S₂)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)

/-- The lengths in a chain that are needed for one stage. -/
structure Lengths (h e m k l w n s N r ρ g j D : ℕ) : Prop where
  radius : r+m+2 ≤ ρ
  first : k ≤ ρ
  second : l+w ≤ ρ
  start : ρ+(g+3*w)+w+m+1 ≤ s
  ends : (h+1)*e+2*r+3 ≤ s
  enter : (h+1)*e+j+1 ≤ s
  list : D*e ≤ s
  finish : s+N+k+l+w+(ρ+(g+3*w)+w+j+3)+(2*r+4+(h+1)*e) ≤ n+1

include hη hS

set_option maxHeartbeats 6000000 in
/-- The small part of the observables after the insertion of registers and the change of their order. -/
theorem tail_wave {μ₀ : ℝ} (hν : 0 ≤ μ₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hh : 1 ≤ h) {e : ℕ} (hm : 2*((h+2)*e)+1 ≤ m) (hw : (h+2)*e ≤ l) (hw' : (h+2)*e ≤ k) (hp : Inner p (l-(h+2)*e)) (he : 1 ≤ e) (hl : 1 ≤ l) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {q : ℝ}, 2 ≤ q → ∃ χ₀ : ℝ, 30 ≤ χ₀ ∧ ∀ {χ : ℝ}, χ₀ ≤ χ →
      ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀) {z : ℝ}
        {A T D : List ι} (hA : A.Nodup), (A++T).Nodup → D.Nodup → (∀ i ∈ A++T, i ∈ D) → (∀ L, SingleFrames X₁ X₂ X P z L h C₀) → (∀ L, SingleFrames W₁ W₂ W P z L h C₀) →
        ∀ {ϖ t : ℝ}, ListBounds P n τ z h χ ϖ t D → χ*Real.sqrt ϖ ≤ 1 → ∀ {s N r ρ g j g₀ : ℕ}, Lengths h e m k l ((h+2)*e) n s N r ρ g j D.length →
          ∀ {N₀ μ a u P₀ B κ ω ε v s₀ : ℝ} {O : Fin 2 → Fin 2 → Mat Ω} {Y : Fin N → Joint Ω d (n+1)}, Stage ξ S β E z h r ρ k s A hA g g₀ N₀ μ a u P₀ B κ ω O Y →
            0 ≤ N₀ → 0 ≤ μ → 0 ≤ a → 0 ≤ u → 0 ≤ P₀ → 0 ≤ κ → χ*(4*N₀+(P₀+A₀*N₀)) ≤ B → κ+t+(1/q)^r+(1/q)^j+ϖ^h ≤ v →
            StageNumbers χ B ε ω (stageSize Λ A₀ ρ g ((h+2)*e) u a ϖ μ) v s₀ (Real.sqrt (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀ : ℕ)) (Real.sqrt N) →
            ∀ {V : Mat Ω}, Vᴴ*V = 1 → ∃ Q, SmallPart (P.short h n D) (E.energy D) β true (fun x : Fin N => s+x+k) (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀) (χ*B)
              (24*χ^3*(B*ε^8)) (24*χ^3*(Real.sqrt (flipLength k l ((h+2)*e) ρ (g+3*((h+2)*e)) j+g₀ : ℕ)*(ω+stageSize Λ A₀ ρ g ((h+2)*e) u a ϖ μ)+s₀*(B*ε)))
              (fun x => turnBy (auxHom Ω (Cfg d (n+1)) V) (turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x))) Q := by
  obtain ⟨C,hC,hfield,Λ,hΛ,hflip⟩ := list_flip X₁ X₂ X W₁ W₂ W h p hη hS β hν hC₀ hm hw hw' hp he hl
  obtain ⟨A₀,hA₀,htail⟩ := tail_step X₁ X₂ X h C β hη hS hC hm
  obtain ⟨Bf,hBf,hflow⟩ := flow_bounds η ξ S β
  refine ⟨A₀,hA₀,Λ,hΛ,fun {q} hq => ?_⟩
  obtain ⟨A₁,hA₁,hflip⟩ := hflip hq
  obtain ⟨c₁,hc₁,hins⟩ := SmallPart.insert η μ₀ β e h he (by linarith : 1 < q)
  obtain ⟨c₂,hc₂,hrel⟩ := SmallPart.relist η μ₀ β e h (by linarith : 1 < q)
  let χ₀ := 30+A₁+c₁+c₂+16*|β|+4*Bf+(5*(‖η.h‖+2*μ₀)+5)
  have hβ := abs_nonneg β
  have hηn := norm_nonneg η.h
  refine ⟨χ₀,by simp only [χ₀]; linarith,fun {χ} hχ {Ω ι} _ _ _ {R γ P n τ} E {z A T D} hA hAT hD hsub hX hW {ϖ t} hb hϖ {s N r ρ g j g₀} len {N₀ μ a u P₀ B κ ω ε v s₀ O Y}
    H hN₀ hμ ha hu hP₀ hκ hNB hv num {V} hV => ?_⟩
  have x₁ : A₁ ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₂ : c₁ ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₃ : c₂ ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₄ : 16*|β| ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₅ : 4*Bf ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have x₆ : 5*(‖η.h‖+2*μ₀)+5 ≤ χ := le_trans (by simp only [χ₀]; linarith) hχ
  have hχ₁ : 1 ≤ χ := num.basic.1
  have hB := num.bound
  have hε := num.pos
  let w := (h+2)*e
  let F := stageSize Λ A₀ ρ g w u a ϖ μ
  let G := flipLength k l w ρ (g+3*w) j+g₀
  have hq₀ : 0 ≤ 1/q := by have : 0 < q := by linarith
                           positivity
  have hqr : 0 ≤ (1/q)^r := pow_nonneg hq₀ _
  have hqj : 0 ≤ (1/q)^j := pow_nonneg hq₀ _
  obtain ⟨lr,lk,ll,ls,le₁,le₂,le₃,lf⟩ := len
  have hwn : (h+2)*e ≤ n+1 := by omega
  have hen : e ≤ n+1 := (Nat.le_mul_of_pos_left e (Nat.succ_pos _)).trans hwn
  -- bounds for a sublist
  have hstate (L : List ι) (hL : L.Nodup) (hL' : ∀ i ∈ L, i ∈ D) : RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ₀) h L ≤ t :=
    (flip_error (A₂:=0) (by linarith) x₆ (by linarith) (by positivity) (pow_nonneg (P.load_nonneg L) (h+1)) (pow_nonneg (R.weight_nonneg z L) (h+1)) (hb.bound L hL hL').2.2).2
  have hlen (L : List ι) (hL : L.Nodup) (hL' : ∀ i ∈ L, i ∈ D) : L.length*e ≤ s :=
    (Nat.mul_le_mul_right e (hL.subperm hL').length_le).trans le₃
  have hAD (i : ι) (hi : i ∈ A) : i ∈ D := hsub i (List.mem_append_left _ hi)
  have ht : 0 ≤ t := (E.stateError_nonneg h D hen).trans (hstate D hD fun _ hi => hi)
  have hϖ₀ : 0 ≤ ϖ := (R.weight_nonneg z D).trans (hb.bound D hD fun _ hi => hi).2.1
  have hϖ₁ : ϖ ≤ 1 := (flip_small (A₂:=0) hχ₁ (by linarith) hϖ₀ hϖ).1
  have hϖh : 0 ≤ ϖ^h := pow_nonneg hϖ₀ h
  have hϖh' : ϖ^h ≤ ϖ := by simpa using pow_le_pow_of_le_one hϖ₀ hϖ₁ hh
  obtain ⟨n₁,n₂⟩ := num.insert_numbers (c:=c₁) (b:=|β|) (κ:=κ) (t:=t) (q:=(1/q)^j) (by linarith) x₂ hβ x₄ hκ ht hqj (by linarith)
  have hσ : 0 ≤ ε^4 := by positivity
  have hYB (x : Fin N) : ‖Y x‖ ≤ B := by
    obtain ⟨Z,hZ⟩ := H.form x
    have hc : s+x+k-1+2 ≤ n+1 := by have := x.isLt; omega
    refine (cutform_norm hZ (hflow (R:=r) hc)).trans (le_trans ?_ hNB)
    have : 4*(N₀*Bf) ≤ χ*(4*N₀) := by nlinarith
    have : P₀ ≤ χ*P₀ := le_mul_of_one_le_left hP₀ hχ₁
    have : 0 ≤ χ*(A₀*N₀) := by positivity
    linarith
  have hKB : κ ≤ B*ε^8 := by
    have h₁ := num.error_le.1
    have h₂ : ε^8 ≤ B*ε^8 := le_mul_of_one_le_left (by positivity) hB
    linarith
  -- the last step, for a list `L` with the small part on the side of the first sites
  have hlast (L : List ι) (hL : L.Nodup) (hL' : ∀ i ∈ L, i ∈ D) {Y₀ Q : Fin N → Joint Ω d (n+1)} {κ₀ ω₀ B₀ : ℝ} {g' : ℕ} (hg : g' ≤ G) (hκ' : 0 ≤ κ₀)
      (hκ₀ : κ₀ ≤ A₁*(B*ε^8)+16*t*B) (hB₀ : B₀ ≤ χ*B) (hB₁ : B ≤ B₀)
      (hω₀ : ω₀ ≤ A₁*(Real.sqrt (G : ℕ)*(c₁*(ω+2*ε^4*(Real.sqrt N*B))+F)+(Real.sqrt (G : ℕ)+Real.sqrt N)*(B*ε)))
      (hY₀ : ∀ x, ‖Y₀ x‖ ≤ B) (hQ : SmallPart (P.short h n L) (E.energy L) β true (fun x : Fin N => s+x+k) g' B₀ κ₀ ω₀ Y₀ Q) :
      ∃ Q, SmallPart (P.short h n D) (E.energy D) β true (fun x : Fin N => s+x+k) G (χ*B) (24*χ^3*(B*ε^8))
        (24*χ^3*(Real.sqrt (G : ℕ)*(ω+F)+s₀*(B*ε))) (fun x => turnBy (auxHom Ω (Cfg d (n+1)) V) (Y₀ x)) Q := by
    obtain ⟨m₁,m₂⟩ := num.relist_numbers (c:=c₁) (c':=c₂) (A:=A₁) (b:=|β|) (κ:=κ) (t:=t) (q:=(1/q)^j) (by linarith) x₂ (by linarith) x₁ (by linarith) x₃ hβ x₄ hκ ht hqj (by linarith)
      hκ₀ hB₀ (by linarith) hω₀
    have h₁ := hrel E hL hD (hb.bound L hL hL').1 (hb.bound D hD fun _ hi => hi).1 hwn (hstate L hL hL') (hstate D hD fun _ hi => hi) hV (j:=j) hκ' hσ n₁
      (fun x => by omega) (fun x => (hY₀ x).trans hB₁) hQ
    exact ⟨_,h₁.mono hg hB₀ m₁ m₂⟩
  have hω := num.wave
  have hF : 0 ≤ F := num.size
  have hG₁ : 1 ≤ Real.sqrt (G : ℕ) := num.first
  rcases eq_or_ne T [] with rfl | hT₀
  · -- no new register is used
    obtain ⟨Q,hQ⟩ := H.small true
    have h₁ := hlast A hA hAD (Nat.le_add_left g₀ _) hκ (hKB.trans (by nlinarith [mul_nonneg ht (by linarith : (0:ℝ) ≤ B),(by positivity : 0 ≤ B*ε^8)])) (by nlinarith) le_rfl ?_ hYB hQ
    · have e₀ (x : Fin N) : turnBy (P.list (n+1) [] 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x) = Y x := by
        rw [show (P.list (n+1) [] 0 (n+1) : Joint Ω d (n+1)) = 1 from rfl,conjTranspose_one,turn_one]
      simpa only [e₀] using h₁
    · have y₁ : 0 ≤ 2*ε^4*(Real.sqrt N*B) := by positivity
      have y₂ : ω ≤ c₁*(ω+2*ε^4*(Real.sqrt N*B))+F := by nlinarith
      have y₃ : 0 ≤ (Real.sqrt (G : ℕ)+Real.sqrt N)*(B*ε) := by positivity
      have y₄ : ω ≤ Real.sqrt (G : ℕ)*(c₁*(ω+2*ε^4*(Real.sqrt N*B))+F) := y₂.trans (le_mul_of_one_le_left (hω.trans y₂) hG₁)
      have y₅ : 0 ≤ Real.sqrt (G : ℕ)*(c₁*(ω+2*ε^4*(Real.sqrt N*B))+F)+(Real.sqrt (G : ℕ)+Real.sqrt N)*(B*ε) := by linarith
      calc ω ≤ _ := by linarith
        _ ≤ _ := le_mul_of_one_le_left y₅ hA₁
  · -- the new registers are inserted
    have hT : T.Nodup := (List.nodup_append.mp hAT).2.1
    have hTD (i : ι) (hi : i ∈ T) : i ∈ D := hsub i (List.mem_append_right _ hi)
    have hTA (i : ι) (hi : i ∈ T) : i ∉ A := fun h' => (List.nodup_append.mp hAT).2.2 i h' i hi rfl
    obtain ⟨b₁,b₂,b₃⟩ := hb.bound (A++T) hAT hsub
    obtain ⟨a₁,a₂,-⟩ := hb.bound A hA hAD
    obtain ⟨t₁,t₂,-⟩ := hb.bound T hT hTD
    have hwA := R.weight_nonneg z A
    have hwT := R.weight_nonneg z T
    have hwL := R.weight_nonneg z (A++T)
    have hf := H.free T hTA
    choose Z hZ using H.form
    have hx (x : Fin N) : ∃ O' E' Y', CutForm 64 h η ξ S β (R.rotor z (A++T) hAT) (P.short h n (A++T)) (s+x+k-1) r ρ (g+3*w) (4*N₀) (4*μ) (4*a+(5120*R.weight z T+4*ϖ^h)*μ)
            (u+A₀^(ρ+g+w+1)*(a+(R.weight z T+ϖ^h)*μ)) (P₀+A₀*N₀) O' E' Y' ∧
          ‖Y'-turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x)‖ ≤ 16*(n+1 : ℕ)*P.load (A++T)^(h+1)*‖Y x‖ :=
      htail P hAT (fun hA₀ => hfield P hA hA₀ (hX A) (a₂.trans hϖ₁) n) (fun _ => hfield P hT hT₀ (hX T) (t₂.trans hϖ₁) n) (t₂.trans hϖ₁) b₁ (hZ x)
        (pow_le_pow_left₀ hwA a₂ h) (pow_le_pow_left₀ hwL b₂ h) (hf x).1 (hf x).2 lr (by omega) (by have := x.isLt; omega)
    choose O' Z' Y' hZ' hY' using hx
    have hZ₂ (x : Fin N) : CutForm 64 h η ξ S β (R.rotor z (A++T) hAT) (P.short h n (A++T)) (s+x+k-1) r ρ (g+3*w) (4*N₀) (4*μ) (4*a+5124*ϖ*μ)
        (u+A₀^(ρ+g+w+1)*(a+2*ϖ*μ)) (P₀+A₀*N₀) (O' x) (Z' x) (Y' x) := by
      refine (hZ' x).mono le_rfl le_rfl le_rfl ?_ ?_ le_rfl
      · have : (5120*R.weight z T+4*ϖ^h)*μ ≤ 5124*ϖ*μ := mul_le_mul_of_nonneg_right (by linarith) hμ
        linarith
      · have : (R.weight z T+ϖ^h)*μ ≤ 2*ϖ*μ := mul_le_mul_of_nonneg_right (by linarith) hμ
        have h₀ : 0 ≤ A₀^(ρ+g+w+1) := by positivity
        have := mul_le_mul_of_nonneg_left (add_le_add_right this a) h₀
        linarith
    let Y₁ (x : Fin N) := turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x)
    have hclose (x : Fin N) : ‖Y' x-Y₁ x‖ ≤ 16*t*B := by
      have h₁ : ((n+1 : ℕ):ℝ)*P.load (A++T)^(h+1) ≤ t := by
        have h₀ := (flip_error (y:=1) (A₂:=0) (by linarith) hχ₁ (by linarith) (by positivity) (pow_nonneg (P.load_nonneg (A++T)) (h+1)) (pow_nonneg hwL (h+1)) b₃).2
        have h₂ := E.error_nonneg (A++T) hen
        have h₃ : ((n+1 : ℕ):ℝ) ≤ ((n+1 : ℕ):ℝ)^2 := le_self_pow₀ (by exact_mod_cast Nat.succ_pos n) two_ne_zero
        have h₄ := mul_le_mul_of_nonneg_right h₃ (pow_nonneg (P.load_nonneg (A++T)) (h+1))
        linarith
      calc _ ≤ 16*(((n+1 : ℕ):ℝ)*P.load (A++T)^(h+1))*‖Y x‖ := by rw [← mul_assoc]; exact hY' x
        _ ≤ 16*t*B := by gcongr; exact hYB x
    have hclose' (x : Fin N) : ‖Y₁ x-Y' x‖ ≤ 16*t*B := by rw [norm_sub_rev]; exact hclose x
    obtain ⟨Q,hQ⟩ := H.small false
    obtain ⟨Q₁,hQ₁⟩ := hins E (D:=A) (A:=T) hAT b₁ hwn ((hlen (A++T) hAT hsub).trans (by omega)) (hstate A hA hAD) (hstate (A++T) hAT hsub) (j:=j) (by linarith) hκ hσ n₁
      (fun x => by have := x.isLt; omega) hYB hQ
    have hQ₂ := hQ₁.near (E.energy_herm (A++T)) hclose
    have c₀ : 0 ≤ 4*N₀+(P₀+A₀*N₀) := by positivity
    have c₁' : A₁*(4*N₀+(P₀+A₀*N₀)) ≤ B := (mul_le_mul_of_nonneg_right x₁ c₀).trans hNB
    have c₃ : A₁*Real.sqrt (R.weight z (A++T)) ≤ 1 := (mul_le_mul x₁ (Real.sqrt_le_sqrt b₂) (Real.sqrt_nonneg _) (by linarith)).trans hϖ
    have c₄ : (L : List ι) → L = A++T → 2*(L.map τ).sum+A₁*((n+1 : ℕ)^2*(P.load L^(h+1)+R.weight z L^(h+1))) ≤ t := by
      rintro L rfl
      refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right x₁ ?_) _) b₃
      have := P.load_nonneg (A++T)
      positivity
    have c₅ : A₁*B*((1/q)^r+t) ≤ ε^8 := by
      refine num.neglect (c:=χ) (by nlinarith [num.basic.2.1,num.basic.2.2.1,num.basic.2.2.2.1]) ?_
      have h₁ : (1/q)^r+t ≤ v := by linarith
      calc _ ≤ χ*B*v := mul_le_mul (mul_le_mul_of_nonneg_right x₁ (by linarith)) h₁ (by linarith) (by positivity)
        _ = _ := by ring
    have hvε := num.error_le.1
    have hω₁ : 0 ≤ c₁*(ω+2*ε^4*(Real.sqrt N*B)) := by positivity
    have hFL : Λ^(2*ρ+(g+3*w)+2)*(u+A₀^(ρ+g+w+1)*(a+2*ϖ*μ)+(4*a+5124*ϖ*μ)+R.weight z (A++T)*(4*μ)) ≤ F :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right b₂ (by linarith)) _) (by positivity)
    have hsize : c₁*(ω+2*ε^4*(Real.sqrt N*B))+Λ^(2*ρ+(g+3*w)+2)*(u+A₀^(ρ+g+w+1)*(a+2*ϖ*μ)+(4*a+5124*ϖ*μ)+R.weight z (A++T)*(4*μ))+A₁*(B*ε^4) ≤ B :=
      le_trans (add_le_add_left (add_le_add_right hFL _) _) (num.insert_wave (by linarith) x₂ (by linarith) x₁).2
    obtain ⟨Q₃,hQ₃⟩ := hflip P hAT (by simp [hT₀]) (hX _) (hW _) c₃ b₁ E (s:=s) (N:=N) (r:=r) (ρ:=ρ) (g:=g+3*w) (j:=j) (g₀:=g₀) (c₄ _ rfl) lr lk ll ls le₁ (hlen _ hAT hsub) lf
      false hε num.le_one hB c₁' (by positivity) (by positivity) (by positivity) (by positivity) hω₁ c₀ n₂ c₅ (by linarith)
      ((pow_le_pow_left₀ hwL b₂ h).trans (by linarith)) hsize hZ₂ hQ₂
    have hQ₄ := hQ₃.near (E.energy_herm (A++T)) hclose'
    have hF₃ : A₁*(Real.sqrt (G : ℕ)*(c₁*(ω+2*ε^4*(Real.sqrt N*B))+Λ^(2*ρ+(g+3*w)+2)*(u+A₀^(ρ+g+w+1)*(a+2*ϖ*μ)+(4*a+5124*ϖ*μ)+R.weight z (A++T)*(4*μ)))+
        (Real.sqrt (G : ℕ)+Real.sqrt N)*(B*ε)) ≤ A₁*(Real.sqrt (G : ℕ)*(c₁*(ω+2*ε^4*(Real.sqrt N*B))+F)+(Real.sqrt (G : ℕ)+Real.sqrt N)*(B*ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hFL _) (Real.sqrt_nonneg _)) _) (by linarith)
    exact hlast (A++T) hAT hsub le_rfl (by positivity) le_rfl (mul_le_mul_of_nonneg_right x₁ (by linarith)) (le_mul_of_one_le_left (by linarith) hA₁) hF₃
      (fun x => by
        refine le_of_eq_of_le (turnBy_norm_eq ?_ _) (hYB x)
        rw [conjTranspose_conjTranspose]
        exact (RegisterEnds.list_unit (P:=P) (n:=n) T 0 (n+1)).1) hQ₄

end Tail
end Kpz.ThermalCorrected
