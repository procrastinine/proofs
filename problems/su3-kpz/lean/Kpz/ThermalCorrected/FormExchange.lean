import Kpz.ThermalCorrected.CutInputs

/-!
# The wave estimate for sums of averaged currents

A family of observables at the cuts of a chain is given, one for each cut. Every observable is a sum of averaged currents with operators on the registers, up to a
remainder. If the family has a small part on one side of the cuts, then it also has a small part on the other side.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m k l : ℕ} [NeZero d]
  {S₁' J₁' : Triple (Mat (Cfg d m))} {S₂' J₂' : Triple (Mat (Cfg d 1))} {J₀' : Triple (Mat (Cfg d m × Cfg d 1))}
  (X₁ : StringAtlas S₁' J₁') (X₂ : StringAtlas S₂' J₂') (X : StringAtlas (Spin.pairSpin S₁' S₂') J₀')
  {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ) (p : Sensor S₁ S₂)
  {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (hS : Spins S S₁' S₂') (β : ℝ)

/-- The size of the inputs of the wave estimate. -/
def formSize (A : ℝ) (ρ g : ℕ) (e a δ v μ : ℝ) : ℝ := A^(2*ρ+g+2)*(e+a+(δ+v)*μ)

theorem exchange_size {c₃ A₁ A₂ A δ v e a μ : ℝ} (hc₃ : 0 ≤ c₃) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hA : (c₃+4)*A₁*A₂ ≤ A) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hv₀ : 0 ≤ v) (hv : v ≤ 1)
    (he : 0 ≤ e) (ha : 0 ≤ a) (hμ : 0 ≤ μ) (ρ g : ℕ) (ω t : ℝ) :
    ω+c₃*(t+A₁^(ρ+g+1)*(e+A₂^(ρ+1)*(a+δ*μ)))+A₁^(ρ+g+1)*(a+e+δ*μ)+(δ+v)*(A₁^(ρ+g+1)*(μ+e)) ≤ ω+formSize A ρ g e a δ v μ+c₃*t := by
  let Λ := (c₃+4)*A₁*A₂
  have hΛ : 0 ≤ Λ := by positivity
  let L := A₁^(ρ+g+1)*A₂^(ρ+1)
  have z₁ : 1 ≤ A₁^(ρ+g+1) := one_le_pow₀ hA₁
  have z₂ : 1 ≤ A₂^(ρ+1) := one_le_pow₀ hA₂
  have z₃ : A₁^(ρ+g+1) ≤ L := le_mul_of_one_le_right (by linarith) z₂
  have z₄ : (c₃+4)*L ≤ A^(2*ρ+g+2) := by
    have y₁ : 1 ≤ c₃+4 := by linarith
    calc (c₃+4)*L ≤ ((c₃+4)*A₁)^(ρ+g+1)*A₂^(ρ+1) := by
          rw [mul_pow]
          simp only [L]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_self_pow₀ y₁ (by omega)) (by linarith)) (by linarith)
      _ ≤ Λ^(ρ+g+1)*Λ^(ρ+1) := by
          have y₂ : (c₃+4)*A₁ ≤ Λ := le_mul_of_one_le_right (by positivity) hA₂
          have y₃ : A₂ ≤ Λ := le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le y₁ hA₁)
          gcongr
      _ = Λ^(2*ρ+g+2) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := pow_le_pow_left₀ hΛ hA _
  have z₅ : 0 ≤ δ*μ := by positivity
  have z₆ : 0 ≤ v*μ := by positivity
  have z₇ : (δ+v)*e ≤ 2*e := mul_le_mul_of_nonneg_right (by linarith) he
  have z₈ : A₁^(ρ+g+1)*(e+A₂^(ρ+1)*(a+δ*μ)) ≤ L*(e+a+δ*μ) := by
    have : A₁^(ρ+g+1)*e ≤ L*e := mul_le_mul_of_nonneg_right z₃ he
    calc _ = A₁^(ρ+g+1)*e+L*(a+δ*μ) := by simp only [L]; ring
      _ ≤ _ := by linarith
  have z₉ : A₁^(ρ+g+1)*(a+e+δ*μ)+(δ+v)*(A₁^(ρ+g+1)*(μ+e)) ≤ L*(4*(e+a+(δ+v)*μ)) := by
    calc _ = A₁^(ρ+g+1)*(a+e+δ*μ+((δ+v)*μ+(δ+v)*e)) := by ring
      _ ≤ A₁^(ρ+g+1)*(4*(e+a+(δ+v)*μ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [add_mul]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right z₃ (by positivity)
  have z₀ : 0 ≤ e+a+(δ+v)*μ := by positivity
  have w₁ : c₃*(A₁^(ρ+g+1)*(e+A₂^(ρ+1)*(a+δ*μ))) ≤ c₃*(L*(e+a+(δ+v)*μ)) := by
    refine mul_le_mul_of_nonneg_left (z₈.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))) (by linarith)
    rw [add_mul]
    linarith
  have w₂ : (c₃+4)*L*(e+a+(δ+v)*μ) ≤ formSize A ρ g e a δ v μ := mul_le_mul_of_nonneg_right z₄ z₀
  nlinarith

theorem exchange_constant {c₀ c₃ A₁ A₂ C₄ b : ℝ} (hc₀ : 1 ≤ c₀) (hc₃ : 1 ≤ c₃) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hC₄ : 0 ≤ C₄) (hb : 0 ≤ b) :
    ∃ A : ℝ, c₀ ≤ A ∧ c₀*(c₃+1) ≤ A ∧ (c₃+4)*A₁*A₂ ≤ A ∧ 4*C₄+16*b ≤ A ∧ A₁+A₂ ≤ A ∧ c₃ ≤ A := by
  have e₁ : 0 ≤ c₀*c₃ := by positivity
  have e₂ : c₃ ≤ c₀*c₃ := le_mul_of_one_le_left (by linarith) hc₀
  have e₃ : 0 ≤ (c₃+4)*A₁*A₂ := by positivity
  refine ⟨c₀*(2*c₃+1)+(c₃+4)*A₁*A₂+(4*C₄+16*b)+(A₁+A₂),?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem exchange_entries {A A₁ A₂ N P₀ P : ℝ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂) (hN : 0 ≤ N) (hP : 0 ≤ P₀) (hA : A₁+A₂ ≤ A) (h : A*(N+P₀) ≤ P) :
    A₁*(N+P₀) ≤ P ∧ A₂*N+P₀ ≤ P ∧ N ≤ P := by
  have e₁ : (A₁+A₂)*(N+P₀) ≤ A*(N+P₀) := mul_le_mul_of_nonneg_right hA (by positivity)
  have e₂ : 0 ≤ (A₁-1)*N := mul_nonneg (by linarith) hN
  have e₃ : 0 ≤ (A₁-1)*P₀ := mul_nonneg (by linarith) hP
  have e₄ : 0 ≤ (A₂-1)*N := mul_nonneg (by linarith) hN
  have e₅ : 0 ≤ (A₂-1)*P₀ := mul_nonneg (by linarith) hP
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem exchange_root {C₄ b N P τ r A ε : ℝ} (hC : 0 ≤ C₄) (hb : 0 ≤ b) (hN : 0 ≤ N) (hNP : N ≤ P) (hP : 1 ≤ P) (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hA : 4*C₄+16*b ≤ A)
    (h : A*P*(r+τ) ≤ ε^8) : Real.sqrt (P*(C₄*(4*N)*(r+τ)+16*(b*τ)*P)) ≤ P*ε^4 := by
  have h₁ : C₄*(4*N)*(r+τ)+16*(b*τ)*P ≤ ε^8 := by
    refine le_trans ?_ h
    calc _ ≤ C₄*(4*P)*(r+τ)+16*(b*(r+τ))*P := by gcongr; linarith
      _ = (4*C₄+16*b)*P*(r+τ) := by ring
      _ ≤ _ := by gcongr
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₂ : 0 ≤ ε^8 := by positivity
  calc _ ≤ P*ε^8 := mul_le_mul_of_nonneg_left h₁ (by linarith)
    _ ≤ P^2*ε^8 := mul_le_mul_of_nonneg_right (by nlinarith) h₂
    _ = _ := by ring

theorem exchange_total {c₀ c₃ A P ε x y ω F t : ℝ} (hc₀ : 0 ≤ c₀) (hc₃ : 0 ≤ c₃) (hA : c₀ ≤ A) (hA' : c₀*(c₃+1) ≤ A) (hP : 0 ≤ P) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hω : 0 ≤ ω) (hF : 0 ≤ F) (h : t ≤ ω+F+c₃*(P*ε^4)) : c₀*(x*t+(x+y)*(P*ε)) ≤ A*(x*(ω+F)+(x+y)*(P*ε)) := by
  have h₁ : ε^4 ≤ ε := by simpa using pow_le_pow_of_le_one hε hε₁ (show 1 ≤ 4 by omega)
  have h₂ : P*ε^4 ≤ P*ε := mul_le_mul_of_nonneg_left h₁ hP
  have h₃ : x*t ≤ x*(ω+F)+c₃*((x+y)*(P*ε)) := by
    calc x*t ≤ x*(ω+F+c₃*(P*ε^4)) := mul_le_mul_of_nonneg_left h hx
      _ ≤ x*(ω+F+c₃*(P*ε)) := by gcongr
      _ = x*(ω+F)+c₃*(x*(P*ε)) := by ring
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ c₀*(x*(ω+F)+c₃*((x+y)*(P*ε))+(x+y)*(P*ε)) := by gcongr
    _ = c₀*(x*(ω+F))+c₀*(c₃+1)*((x+y)*(P*ε)) := by ring
    _ ≤ A*(x*(ω+F))+A*((x+y)*(P*ε)) := by gcongr
    _ = _ := by ring

include hη hS

/-- The wave estimate for a family of sums of averaged currents. The constant with a large exponent does not depend on the rate `q` of the locality. -/
theorem form_exchange (hC : 0 ≤ C) (hK : 0 ≤ K) (B : ℝ) (m₀ : ℕ) {w : ℕ} (hm : 2*w+1 ≤ m) (hw : w ≤ l) (hw' : w ≤ k) (hp : Inner p (l-w)) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {q : ℝ}, 2 ≤ q → ∃ A : ℝ, 1 ≤ A ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ}, A*Real.sqrt δ ≤ 1 →
      ∀ {T : Steps (Joint α d (n+1))} {s N : ℕ} {E : Joint α d (n+1)} {v τ : ℝ}, RowField X₁ X₂ X K h C G T w → ∀ (D : CutSystem W₁ W₂ W K h C η G T w s N E B v τ)
        {V : Bool → Joint α d (n+1)}, (∀ b, EndEnergy η T b m₀ B τ E (V b)) → v ≤ 1 → ∀ {R ρ g j g₀ : ℕ}, 1 ≤ k →
        R+m+2 ≤ ρ → k ≤ ρ → l+w ≤ ρ → ρ+g+w+m+1 ≤ s → m₀+2*R+3 ≤ s → s+N+k+l+w+(ρ+g+w+j+3)+(2*R+4+m₀) ≤ n+1 →
        ∀ (b : Bool) {O : Fin N → Fin 2 → Fin 2 → Mat α} {Z Y Q : Fin N → Joint α d (n+1)} {N₀ P₀ μ a e P ε ω κ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ P → A*(N₀+P₀) ≤ P → 0 ≤ κ →
        κ+16*(|β| *τ)*P ≤ ε^8 → A*P*((1/q)^R+τ) ≤ ε^8 → (1/q)^j ≤ ε^8 → δ^h ≤ ε^8 → ω+formSize Λ ρ g e a δ v μ+A*(P*ε^4) ≤ P →
        (∀ x : Fin N, CutForm K h η ξ S β G T (s+x+k-1) R ρ g N₀ μ a e P₀ (O x) (Z x) (Y x)) → SmallPart T E β b (fun x : Fin N => s+x+k) g₀ P κ ω Y Q →
        ∃ Q' : Fin N → Joint α d (n+1), SmallPart T E β (!b) (fun x : Fin N => s+x+k) (k+l+w+(ρ+g+w+1+j+2)+g₀) (A*P) (A*(P*ε^8))
          (A*(Real.sqrt (k+l+w+(ρ+g+w+1+j+2)+g₀ : ℕ)*(ω+formSize Λ ρ g e a δ v μ)+(Real.sqrt (k+l+w+(ρ+g+w+1+j+2)+g₀ : ℕ)+Real.sqrt N)*(P*ε))) Y Q' := by
  obtain ⟨A₁,hA₁,h₁⟩ := cut_sizes X₁ X₂ X K h C hη hS β hC hK B hm
  obtain ⟨A₂,hA₂,h₂⟩ := remainders X₁ X₂ X K h C β hη hS hC hK hm
  obtain ⟨c₃,hc₃,h₃⟩ := side_projection W₁ W₂ W K h C η p β B hw hw' hp
  have hΛ : 1 ≤ (c₃+4)*A₁*A₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hA₁) hA₂
  refine ⟨(c₃+4)*A₁*A₂,hΛ,fun {q} hq => ?_⟩
  obtain ⟨c₀,hc₀,h₀⟩ := wave_exchange W₁ W₂ W K h C η p hC hK β B hw hw' hp (by linarith : 1 < q)
  obtain ⟨C₄,hC₄,h₄⟩ := main_orthogonal hη β B m₀ hq
  have hβ := abs_nonneg β
  obtain ⟨A,hA⟩ := exchange_constant hc₀ hc₃ hA₁ hA₂ hC₄.le hβ
  refine ⟨A,hc₀.trans hA.1,fun {n α} _ _ _ {δ G} hx {T s N E v τ} F D {V} ends hv {R ρ g j g₀} hk hρ hkρ hlρ hs hs' hn b {O Z Y Q N₀ P₀ μ a e P ε ω κ}
    hε hε₁ hP hNP hκ hκε hRε hj hδh hu hZ hQ => ?_⟩
  let Λ := (c₃+4)*A₁*A₂
  have hδ := F.pos
  have hδ₁ := F.small
  have hq₀ : (0:ℝ) ≤ (1/q)^R := by positivity
  have hτ : 0 ≤ τ := (norm_nonneg _).trans (ends true).near
  have hP₀ : 0 < P := by linarith
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    exact ⟨Q,⟨fun x => x.elim0,fun x => x.elim0,fun x => x.elim0,fun x => x.elim0,fun c hc => by
      rw [univ_eq_empty,sum_empty,Nat.cast_zero,Real.sqrt_zero,mul_zero]
      exact (thermalNorm_le E β _ D.herm).trans norm_zero.le⟩⟩
  let x₀ : Fin N := ⟨0,hN⟩
  have hN₀ : 0 ≤ N₀ := (norm_nonneg _).trans ((hZ x₀).entry 0 0)
  have hP₁ : 0 ≤ P₀ := (norm_nonneg _).trans (hZ x₀).bound
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans ((hZ x₀).size 0 0)
  have he : 0 ≤ e := (normalizedHS_nonneg _).trans (hZ x₀).rest
  have ha : 0 ≤ a := (wobble_nonneg K h hδ.le G _).trans ((hZ x₀).drift 0 0)
  have hv₀ : 0 ≤ v := (norm_nonneg _).trans (D.V_turn x₀ 0 0)
  have hAP := exchange_entries hA₁ hA₂ hN₀ hP₁ hA.2.2.2.2.1 hNP
  let c (x : Fin N) := s+x+k-1
  have hcx (x : Fin N) : s+x+k = c x+1 := by simp only [c]; omega
  let μ₁ := A₁^(ρ+g+1)*(μ+e)
  let a₁ := A₁^(ρ+g+1)*(a+e+δ*μ)
  let e₁ := c₃*(P*ε^4+A₁^(ρ+g+1)*(e+A₂^(ρ+1)*(a+δ*μ)))
  have hsum : ω+e₁+a₁+(δ+v)*μ₁ ≤ ω+formSize Λ ρ g e a δ v μ+c₃*(P*ε^4) :=
    exchange_size (by linarith) hA₁ hA₂ le_rfl hδ.le hδ₁ hv₀ hv he ha hμ ρ g ω (P*ε^4)
  have hbox (x : Fin N) : D.V x ∈ box α d (n+1) (c x-(ρ+g+w)) (c x+2+(ρ+g+w)) :=
    (D.V_sites x).mono (between_mono (by have := hcx x; omega) (by have := hcx x; omega))
  have hsz (x : Fin N) := h₁ F (hZ x) hρ (by have := hcx x; omega) (by have := hcx x; have := x.isLt; omega) (D.V_herm x) (hbox x) (D.V_norm x)
  have hside (x : Fin N) : thermalNorm (reference η α n (s+x) (s+x+(k+l+w))) β ((rowSides η (D.frame x) D.rows hw hp β).side K h C (!b)
      (turnBy (rowMatrix T 0 (s+x+k)) (Y x)*shift (cutEnergy η α (D.V x)) (reference η α n (s+x) (s+x+(k+l+w))) β)) ≤ e₁ := by
    obtain ⟨O',Q',q₁,q₂,q₃,q₄,q₅⟩ := h₂ F (hZ x) hρ (by have := hcx x; omega) (by have := hcx x; have := x.isLt; omega) (!b)
    have k₁ : ∀ F', InSide T (!b) (s+x+k) F' → ‖gibbs E β (F'ᴴ*(Y x-Q'))‖ ≤ C₄*(4*N₀)*((1/q)^R+τ)*‖F'‖ := fun F' hF' => by
      rw [q₁]
      have y := hcx x
      have y' := x.isLt
      rw [hcx x] at hF'
      refine h₄ F.rows (ends (!b)) (c:=c x) (R:=R) (by omega) (by omega) ?_ ?_ O' q₂ F' hF'
      · cases b
        · change c x-ρ ≤ n+1
          omega
        · change c x+2+ρ ≤ n+1
          omega
      · cases b
        · change c x-ρ+(R+1) ≤ c x
          omega
        · change c x+2+R+1+w ≤ c x+2+ρ
          omega
    have k₂ := h₃ D (!b) x ((hsz x).2.1.trans hAP.1) (q₄.trans hAP.2.1) (by positivity) k₁
    have k₃ := (hsz x).2.2.1 Q' q₅
    rw [← hcx x] at k₃
    refine k₂.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (k₃.trans (mul_le_mul_of_nonneg_left q₃ (by positivity)))) (by linarith))
    exact exchange_root hC₄.le hβ hN₀ hAP.2.2 hP hτ hq₀ hA.2.2.2.1 hRε
  have hhyb (x : Fin N) : turnBy (rowMatrix T 0 (s+x+k)) (Y x) ∈ box α d (n+1) (s+x-(ρ+g+w+1)) (s+x+(k+l+w)+(ρ+g+w+1)) := by
    have k₁ := (hsz x).1
    rw [← hcx x] at k₁
    exact box_mono (by have := hcx x; omega) (by have := hcx x; omega) k₁
  have hcm := hA.2.1
  have hPε : 0 ≤ P*ε^4 := by positivity
  have hcA : c₃*(P*ε^4) ≤ A*(P*ε^4) := mul_le_mul_of_nonneg_right hA.2.2.2.2.2 hPε
  have hres := h₀ ((mul_le_mul_of_nonneg_right hA.1 (Real.sqrt_nonneg _)).trans hx) D j (ρ+g+w+1) g₀ b hε hε₁ hP hκ hκε hj hδh
    (hsum.trans (by linarith)) (by omega) hhyb (fun x => (hsz x).2.1.trans hAP.1) hQ (fun x => by
      have k₁ := (hsz x).2.2.2.1
      rwa [← hcx x] at k₁) hside (fun x i i' => by
      have k₁ := (hsz x).2.2.2.2 i i'
      rwa [← hcx x] at k₁)
  obtain ⟨Q',hQ'⟩ := hres
  refine ⟨Q',hQ'.mono le_rfl (mul_le_mul_of_nonneg_right hA.1 hP₀.le) (mul_le_mul_of_nonneg_right hA.1 (by positivity)) ?_⟩
  exact exchange_total (by linarith) (by linarith) hA.1 hA.2.1 hP₀.le hε.le hε₁ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ((thermalNorm_nonneg _ _ _).trans (hQ.size x₀))
    (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)) hsum

end Kpz.ThermalCorrected
