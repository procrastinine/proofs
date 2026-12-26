import Kpz.ThermalCorrected.FormExchange
import Kpz.ThermalCorrected.ListStates
import Kpz.ThermalCorrected.ListSystem

/-!
# The wave estimate for lists of registers

The rows of a list of registers give the frames, the energies at the cuts and the energies at the two ends that the wave estimate needs. The estimate then moves a small
part of a family of observables from one side of the cuts to the other side.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Constants
variable {d k l : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀} {K : ℝ} {h : ℕ} {C C' : ℝ} {η ξ : Bond d}
  {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The frame of a window with a larger constant. -/
def RowFrame.mono {n o : ℕ} {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d n)} {ho : o+(k+l) ≤ n} (F : RowFrame W₁ W₂ W K h C G T o ho) (hC : 0 ≤ C) (h' : C ≤ C') :
    RowFrame W₁ W₂ W K h C' G T o ho :=
  have hδ : 0 ≤ δ*δ^h := by have := F.pos; positivity
  have h₁ : C*(δ*δ^h) ≤ C'*(δ*δ^h) := mul_le_mul_of_nonneg_right h' hδ
  have h₂ : 0 ≤ C'*(δ*δ^h) := mul_nonneg (hC.trans h') hδ
  { F with
    follows := F.follows.mono h' h₁ F.pos.le h₂
    first := F.first.mono h' h₁ F.pos.le h₂
    second := F.second.mono h' h₁ F.pos.le h₂ }

/-- A system of cuts with larger constants. -/
def CutSystem.mono {n w s N : ℕ} {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d (n+1))} {E : Joint α d (n+1)} {B B' v τ τ' : ℝ} (D : CutSystem W₁ W₂ W K h C η G T w s N E B v τ)
    (hC : 0 ≤ C) (h' : C ≤ C') (hB : B ≤ B') (hτ : τ ≤ τ') : CutSystem W₁ W₂ W K h C' η G T w s N E B' v τ' where
  rows := D.rows
  space := D.space
  frame x := (D.frame x).mono hC h'
  herm := D.herm
  V := D.V
  V_herm := D.V_herm
  V_sites := D.V_sites
  V_norm x := (D.V_norm x).trans hB
  V_turn := D.V_turn
  near x := (D.near x).trans hτ

omit [Nonempty α] in
theorem EndEnergy.grow {T : Steps (Joint α d (n+1))} {b : Bool} {m : ℕ} {B B' t t' : ℝ} {F X : Joint α d (n+1)} (H : EndEnergy η T b m B t F X) (hB : B ≤ B') (ht : t ≤ t') :
    EndEnergy η T b m B' t' F X := ⟨H.herm,H.term,H.sites,H.norm.trans hB,H.near.trans ht⟩

end Constants

section Arithmetic

theorem flip_small {A A₂ δ : ℝ} (hA : 1 ≤ A) (hA₂ : A₂ ≤ A) (hδ : 0 ≤ δ) (h : A*Real.sqrt δ ≤ 1) : δ ≤ 1 ∧ A₂*δ ≤ 1 := by
  have hx : Real.sqrt δ ≤ 1 := (le_mul_of_one_le_left (Real.sqrt_nonneg _) hA).trans h
  have hδx : δ ≤ Real.sqrt δ := by
    calc δ = Real.sqrt δ*Real.sqrt δ := (Real.mul_self_sqrt hδ).symm
      _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg _) hx
  exact ⟨hδx.trans hx,(mul_le_mul hA₂ hδx hδ (by linarith)).trans h⟩

theorem flip_error {A A₂ y c x lam δ t : ℝ} (hA₂ : A₂ ≤ A) (hy : y ≤ A) (hA : 0 ≤ A) (hx : 0 ≤ x) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (h : c+A*(x*(lam+δ)) ≤ t) :
    c+A₂*(x*δ) ≤ t ∧ c+y*x*lam ≤ t := by
  have h₁ : A₂*(x*δ) ≤ A*(x*δ) := mul_le_mul_of_nonneg_right hA₂ (mul_nonneg hx hδ)
  have h₂ : y*(x*lam) ≤ A*(x*lam) := mul_le_mul_of_nonneg_right hy (mul_nonneg hx hlam)
  have h₃ : 0 ≤ A*(x*lam) := by positivity
  have h₄ : 0 ≤ A*(x*δ) := by positivity
  have h₅ : A*(x*(lam+δ)) = A*(x*lam)+A*(x*δ) := by ring
  constructor
  · linarith
  · rw [mul_assoc]; linarith

theorem flip_power {Λ A₂ u a δ μ : ℝ} (hΛ : 1 ≤ Λ) (hA₂ : 0 ≤ A₂) (hu : 0 ≤ u) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (n : ℕ) :
    Λ^(n+1)*(u+a+(δ+A₂*δ)*μ) ≤ (Λ*(1+A₂))^(n+1)*(u+a+δ*μ) := by
  have y₁ : 1 ≤ 1+A₂ := by linarith
  have y₂ : 0 ≤ u+a+δ*μ := by positivity
  have y₃ : u+a+(δ+A₂*δ)*μ ≤ (1+A₂)*(u+a+δ*μ) := by nlinarith [mul_nonneg hA₂ hu,mul_nonneg hA₂ ha]
  calc _ ≤ Λ^(n+1)*((1+A₂)*(u+a+δ*μ)) := mul_le_mul_of_nonneg_left y₃ (by positivity)
    _ = Λ^(n+1)*(1+A₂)*(u+a+δ*μ) := by ring
    _ ≤ Λ^(n+1)*(1+A₂)^(n+1)*(u+a+δ*μ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ y₁ (by omega)) (by positivity)) y₂
    _ = _ := by rw [mul_pow]

theorem flip_result {A A₁ x y ω F F' B ε : ℝ} (hA : A₁ ≤ A) (hA₀ : 0 ≤ A₁) (hx : 0 ≤ x) (hy : 0 ≤ y) (hω : 0 ≤ ω) (hF : 0 ≤ F) (hFF : F ≤ F') (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    A₁*(x*(ω+F)+(x+y)*(B*ε)) ≤ A*(x*(ω+F')+(x+y)*(B*ε)) := by
  have hF' := hF.trans hFF
  have hA' := hA₀.trans hA
  gcongr

theorem weight_pos {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (R : Registers Ω ι) (z : ℝ) {L : List ι} (h : L ≠ []) : 0 < R.weight z L := by
  obtain ⟨i,T,rfl⟩ := List.exists_cons_of_ne_nil h
  have e₁ : R.weight z (i :: T) = R.rate z i+R.weight z T := by rw [Registers.weight,List.map_cons,List.sum_cons]; rfl
  linarith [R.rate_pos z i,R.weight_nonneg z T]

end Arithmetic

variable {d m k l : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ) (p : Sensor S₁ S₂)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)

/-- The length by which the support of a small part grows. -/
def flipLength (k l w ρ g j : ℕ) : ℕ := k+l+w+(ρ+g+w+1+j+2)

include hη hS

/-- A small part of a family of observables moves to the other side of the cuts. -/
theorem list_flip {μ₀ : ℝ} (hν : 0 ≤ μ₀) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {e : ℕ} (hm : 2*((h+2)*e)+1 ≤ m) (hw : (h+2)*e ≤ l) (hw' : (h+2)*e ≤ k) (hp : Inner p (l-(h+2)*e)) (he : 1 ≤ e) (hl : 1 ≤ l) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} (P : RegisterRows R d e γ) {z : ℝ} {L : List ι} (hL : L.Nodup), L ≠ [] →
        SingleFrames X₁ X₂ X P z L h C₀ → R.weight z L ≤ 1 → ∀ n, RowField X₁ X₂ X 64 h C (R.rotor z L hL) (P.short h n L) ((h+2)*e)) ∧
      ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {q : ℝ}, 2 ≤ q → ∃ A : ℝ, 1 ≤ A ∧
        ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} (P : RegisterRows R d e γ) {z : ℝ} {L : List ι} (hL : L.Nodup), L ≠ [] →
          SingleFrames X₁ X₂ X P z L h C₀ → SingleFrames W₁ W₂ W P z L h C₀ → A*Real.sqrt (R.weight z L) ≤ 1 → P.load L ≤ 1 →
          ∀ {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀) {s N r ρ g j g₀ : ℕ} {t : ℝ}, 2*(L.map τ).sum+A*((n+1 : ℕ)^2*(P.load L^(h+1)+R.weight z L^(h+1))) ≤ t →
            r+m+2 ≤ ρ → k ≤ ρ → l+(h+2)*e ≤ ρ → ρ+g+(h+2)*e+m+1 ≤ s → (h+1)*e+2*r+3 ≤ s → L.length*e ≤ s →
            s+N+k+l+(h+2)*e+(ρ+g+(h+2)*e+j+3)+(2*r+4+(h+1)*e) ≤ n+1 →
            ∀ (b : Bool) {O : Fin N → Fin 2 → Fin 2 → Mat Ω} {Z Y Q : Fin N → Joint Ω d (n+1)} {N₀ P₀ μ a u B ε ω κ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ B → A*(N₀+P₀) ≤ B → 0 ≤ κ →
            0 ≤ μ → 0 ≤ a → 0 ≤ u → 0 ≤ ω → 0 ≤ N₀+P₀ → κ+16*(|β| *t)*B ≤ ε^8 → A*B*((1/q)^r+t) ≤ ε^8 → (1/q)^j ≤ ε^8 → R.weight z L^h ≤ ε^8 →
            ω+Λ^(2*ρ+g+2)*(u+a+R.weight z L*μ)+A*(B*ε^4) ≤ B →
            (∀ x : Fin N, CutForm 64 h η ξ S β (R.rotor z L hL) (P.short h n L) (s+x+k-1) r ρ g N₀ μ a u P₀ (O x) (Z x) (Y x)) →
            SmallPart (P.short h n L) (E.energy L) β b (fun x : Fin N => s+x+k) g₀ B κ ω Y Q →
            ∃ Q', SmallPart (P.short h n L) (E.energy L) β (!b) (fun x : Fin N => s+x+k) (flipLength k l ((h+2)*e) ρ g j+g₀) (A*B) (A*(B*ε^8))
              (A*(Real.sqrt (flipLength k l ((h+2)*e) ρ g j+g₀ : ℕ)*(ω+Λ^(2*ρ+g+2)*(u+a+R.weight z L*μ))+
                (Real.sqrt (flipLength k l ((h+2)*e) ρ g j+g₀ : ℕ)+Real.sqrt N)*(B*ε))) Y Q' := by
  obtain ⟨C₁,hC₁,h₁⟩ := exists_frames X₁ X₂ X h hC₀
  obtain ⟨C₂,hC₂,A₂,hA₂,h₂⟩ := exists_system W₁ W₂ W η h hC₀ hν
  let C := C₁+C₂
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  have hC₁' : C₁ ≤ C := le_add_of_nonneg_right hC₂
  have hC₂' : C₂ ≤ C := le_add_of_nonneg_left hC₁
  have hη₀ := norm_nonneg η.h
  have hfield : ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} (P : RegisterRows R d e γ) {z : ℝ} {L : List ι} (hL : L.Nodup), L ≠ [] →
        SingleFrames X₁ X₂ X P z L h C₀ → R.weight z L ≤ 1 → ∀ n, RowField X₁ X₂ X 64 h C (R.rotor z L hL) (P.short h n L) ((h+2)*e) := by
    intro Ω ι _ _ _ R γ P z L hL hL₀ hF hδ n
    have hpos := weight_pos R z hL₀
    exact ⟨(P.listRow (n+1) hL).system _,hpos,hδ,fun o ho => (h₁ P hL hF hδ hpos ho).map fun F => F.mono hC₁ hC₁'⟩
  obtain ⟨Λ,hΛ,H⟩ := form_exchange X₁ X₂ X W₁ W₂ W 64 h C p hη hS β hC (by norm_num) (3+2*‖η.h‖+6*μ₀) ((h+1)*e) hm hw hw' hp
  refine ⟨C,hC,hfield,Λ*(1+A₂),one_le_mul_of_one_le_of_one_le hΛ (by linarith),fun {q} hq => ?_⟩
  obtain ⟨A₁,hA₁,H⟩ := H hq
  let A := A₁+A₂+(5*(‖η.h‖+2*μ₀)+5)
  have hA₁' : A₁ ≤ A := by simp only [A]; linarith
  have hA₂' : A₂ ≤ A := by simp only [A]; linarith
  have hA₃' : 5*(‖η.h‖+2*μ₀)+5 ≤ A := by simp only [A]; linarith
  have hA : 1 ≤ A := hA₁.trans hA₁'
  refine ⟨A,hA,fun {Ω ι} _ _ _ {R γ} P {z L} hL hL₀ hX hW hδA hD {n τ} E {s N r ρ g j g₀ t} ht hr hkρ hlρ hs hs₂ hs₃ hn b {O Z Y Q N₀ P₀ μ a u B ε ω κ}
    hε hε₁ hB hNB hκ hμ₀ ha₀ hu₀ hω₀ hNP hκε hrε hjε hδε hu hZ hQ => ?_⟩
  let δ := R.weight z L
  have hδ₀ : 0 ≤ δ := R.weight_nonneg z L
  obtain ⟨hδ₁,hv⟩ := flip_small hA hA₂' hδ₀ hδA
  have hpos : 0 < δ := weight_pos R z hL₀
  have hw₁ : e ≤ (h+2)*e := Nat.le_mul_of_pos_left e (Nat.succ_pos _)
  have hτ₀ : 0 ≤ (L.map τ).sum := E.error_nonneg L (by omega)
  obtain ⟨ht₁,ht₂⟩ := flip_error hA₂' hA₃' (by linarith) (by positivity) (pow_nonneg (P.load_nonneg L) (h+1)) (pow_nonneg hδ₀ (h+1)) ht
  obtain ⟨D⟩ := h₂ P hL hW hδ₁ hpos hD hw' he hl E (s:=s) (N:=N) (by omega) (by omega)
  have D' := D.mono hC₂ hC₂' le_rfl ht₁
  have hends (b : Bool) : ∃ V, EndEnergy η (P.short h n L) b ((h+1)*e) (3+2*‖η.h‖+6*μ₀) t (E.energy L) V := by
    cases b
    · obtain ⟨V,hV⟩ := E.right_state hL h hD he (by omega) (by omega)
      exact ⟨V,hV.grow (RegisterEnds.endSize_le η hν) ht₂⟩
    · obtain ⟨V,hV⟩ := E.left_state hL h hD (by omega) hτ₀
      exact ⟨V,hV.grow (RegisterEnds.endSize_le η hν) ht₂⟩
  choose V hV using hends
  let F := Λ^(2*ρ+g+2)*(u+a+(δ+A₂*δ)*μ)
  let F' := (Λ*(1+A₂))^(2*ρ+g+2)*(u+a+δ*μ)
  have hFF : F ≤ F' := flip_power hΛ hA₂ hu₀ ha₀ hδ₀ hμ₀ (2*ρ+g+1)
  have hF : 0 ≤ F := by positivity
  have hB₀ : 0 ≤ B := by linarith
  have ht₀ : 0 ≤ (1/q)^r+t := add_nonneg (by positivity) ((norm_nonneg _).trans (hV true).near)
  have c₁ : A₁*(N₀+P₀) ≤ B := (mul_le_mul_of_nonneg_right hA₁' hNP).trans hNB
  have c₂ : A₁*B*((1/q)^r+t) ≤ ε^8 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₁' hB₀) ht₀).trans hrε
  have c₃ : A₁*(B*ε^4) ≤ A*(B*ε^4) := mul_le_mul_of_nonneg_right hA₁' (by positivity)
  have c₄ : ω+formSize Λ ρ g u a δ (A₂*δ) μ+A₁*(B*ε^4) ≤ B := by
    change ω+F+_ ≤ _
    change ω+F'+_ ≤ _ at hu
    linarith
  obtain ⟨Q',hQ'⟩ := H ((mul_le_mul_of_nonneg_right hA₁' (Real.sqrt_nonneg _)).trans hδA) (hfield P hL hL₀ hX hδ₁ n) D' hV hv (R:=r) (ρ:=ρ) (g:=g) (j:=j) (g₀:=g₀)
    (by omega) hr hkρ hlρ hs hs₂ hn b hε hε₁ hB c₁ hκ hκε c₂ hjε hδε c₄ hZ hQ
  refine ⟨Q',hQ'.mono le_rfl (mul_le_mul_of_nonneg_right hA₁' hB₀) (mul_le_mul_of_nonneg_right hA₁' (by positivity)) ?_⟩
  exact flip_result hA₁' (by linarith) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hω₀ hF hFF hB₀ hε.le

end Kpz.ThermalCorrected
