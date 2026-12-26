import Kpz.ThermalCorrected.EndChange
import Kpz.ThermalCorrected.ListSystem

/-!
# The states of lists of registers

The energy of a list of registers is the energy of the chain with a bounded operator near the left end. After the conjugation by the
complete rows of the list it is the energy of the chain with a bounded operator near the right end. The supports of these operators do not depend
on the list. Small parts of families of operators can therefore be transferred from one list to another.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace Nat
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {c : ℝ}

/-- The rows of a list with a bounded memory. -/
def RegisterRows.short (P : RegisterRows R d e c) (h n : ℕ) (L : List ι) : Steps (Joint Ω d (n+1)) := Window.truncate (P.list (n+1) L) ((h+2)*e)

namespace RegisterEnds
variable {η : Bond d} {P : RegisterRows R d e c} {τ : ι → ℝ} {μ : ℝ} (E : RegisterEnds P η n τ μ)

/-- The energy of a chain with the incoming term of a list. -/
def energy (L : List ι) : Joint Ω d (n+1) := siteHom _ _ (bondEnergy η univ)+E.incoming L

omit [Nonempty Ω] in
theorem energy_herm (L : List ι) : (E.energy L)ᴴ = E.energy L := cutEnergy_herm η (E.incoming_herm L)

theorem energy_norm {L : List ι} (hD : P.load L ≤ 1) (he : 1 ≤ e) (hL : L.length*e ≤ n+1) : ‖E.energy L‖ ≤ (n+1 : ℕ)*(‖η.h‖+2*μ+1) := by
  have hμ := E.size_nonneg
  have k₁ : ‖siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)‖ ≤ n*‖η.h‖ := by
    refine (norm_siteHom Ω _).trans ((bondEnergy_norm η _).trans_eq ?_)
    rw [card_univ,Fintype.card_fin]
  have k₂ : (L.length : ℝ) ≤ n+1 := by exact_mod_cast (Nat.le_mul_of_pos_right _ he).trans hL
  have k₃ : ‖E.incoming L‖ ≤ 1+2*μ*(n+1) := (E.incoming_norm L).trans (add_le_add hD (mul_le_mul_of_nonneg_left k₂ (by positivity)))
  refine (norm_add_le _ _).trans ((add_le_add k₁ k₃).trans ?_)
  push_cast
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n),norm_nonneg η.h]

variable (μ) in
/-- The error of the energies of a list. -/
def stateError (h : ℕ) (L : List ι) : ℝ := 2*(L.map τ).sum+(5*(‖η.h‖+2*μ)+5)*(n+1 : ℕ)^2*P.load L^(h+1)

variable (μ) in
/-- A bound for the norms of the end terms of lists. -/
def endSize : ℝ := 3*(1+2*μ)

omit [Nonempty Ω] in
theorem tail_le {D : ℝ} (hD : 0 ≤ D) (hD' : D ≤ 1) (h : ℕ) : 0 ≤ D^(h+1)/((h+1)! : ℝ) ∧ D^(h+1)/((h+1)! : ℝ) ≤ D^(h+1) ∧ D*(D^(h+1)/((h+1)! : ℝ)) ≤ D^(h+1) := by
  have h₁ : D^(h+1)/((h+1)! : ℝ) ≤ D^(h+1) := div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have h₂ : 0 ≤ D^(h+1)/((h+1)! : ℝ) := by positivity
  exact ⟨h₂,h₁,(mul_le_of_le_one_left h₂ hD').trans h₁⟩

theorem endSize_le (η : Bond d) (hμ : 0 ≤ μ) : endSize μ ≤ 3+2*‖η.h‖+6*μ := by
  rw [endSize]
  linarith [norm_nonneg η.h]

theorem end_norm {D : ℝ} (hμ : 0 ≤ μ) (hD : 0 ≤ D) (hD' : D ≤ 1) : (D+2*μ)*Real.exp D ≤ endSize μ := by
  have h₁ : Real.exp D ≤ 3 := (Real.exp_le_exp.mpr hD').trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  calc (D+2*μ)*Real.exp D ≤ (1+2*μ)*3 := mul_le_mul (by linarith) h₁ (Real.exp_pos D).le (by positivity)
    _ = _ := mul_comm _ _

/-- The term of the energy near the first site. -/
theorem left_state {L : List ι} (hL : L.Nodup) (h : ℕ) (hD : P.load L ≤ 1) (hn : (h+2)*e ≤ n+1) (hτ : 0 ≤ (L.map τ).sum) :
    ∃ X, EndEnergy η (P.short h n L) true ((h+1)*e) (endSize μ) (stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L) (E.energy L) X := by
  have hD₀ := P.load_nonneg L
  have hμ := E.size_nonneg
  obtain ⟨A,Z,hA,hr,hZ⟩ := E.incoming_heads hL
  have hpos : (h+2)*e = e+(h+1)*e := by ring
  replace hZ := hZ (by omega)
  have hk (k : ℕ) (hk : k ∈ range (h+1)) : e+(k+1)*e ≤ n+1 ∧ e+k*e ≤ (h+1)*e := by
    have k₁ : (k+1)*e ≤ (h+1)*e := Nat.mul_le_mul_right e (mem_range.mp hk)
    have k₂ : (k+1)*e = e+k*e := by ring
    omega
  obtain ⟨t₁,t₂,t₃⟩ := tail_le hD₀ hD h
  refine ⟨Train.herm (∑ k ∈ range (h+1), A k),E.energy_herm L,Train.herm_star _,?_,?_,?_⟩
  · have k₁ : OnSites (between (n+1) 0 ((h+1)*e)) (∑ k ∈ range (h+1), A k) :=
      OnSites.sum _ fun k hk' => (hA.inside k (hk k hk').1).1.mono (between_mono le_rfl (hk k hk').2)
    exact OnSites.smul (k₁.add k₁.star) _
  · refine (Train.herm_le _).trans ((norm_sum_le_of_le _ fun k hk' => (hA.inside k (hk k hk').1).2).trans ?_)
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hD₀ _) (by positivity)).trans (end_norm hμ hD₀ hD)
  · change ‖turnBy 1 (E.energy L)-_‖ ≤ _
    rw [turn_one]
    have k₁ : E.energy L-cutEnergy η Ω (Train.herm (∑ k ∈ range (h+1), A k)) = -(Train.herm (∑ k ∈ range (h+1), A k)-E.incoming L) := by
      rw [energy,cutEnergy]
      abel
    rw [k₁,norm_neg]
    refine (herm_near (E.incoming_herm L)).trans ?_
    rw [norm_sub_rev]
    have k₁ : ‖E.incoming L-∑ k ∈ range (h+1), A k‖ ≤ (L.map τ).sum+(P.load L+2*μ)*(P.load L^(h+1)/((h+1)! : ℝ)) := by
      have := norm_sub_le_norm_sub_add_norm_sub (E.incoming L) Z (∑ k ∈ range (h+1), A k)
      exact this.trans (add_le_add hZ (hr h (by omega)))
    refine k₁.trans ?_
    have k₂ : (1:ℝ) ≤ ((n+1 : ℕ):ℝ)^2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
    have k₃ : 0 ≤ P.load L^(h+1) := by positivity
    have k₄ : (P.load L+2*μ)*(P.load L^(h+1)/((h+1)! : ℝ)) ≤ (1+2*μ)*P.load L^(h+1) := by gcongr
    have k₅ : 1+2*μ ≤ (5*(‖η.h‖+2*μ)+5)*(n+1 : ℕ)^2 := by nlinarith [norm_nonneg η.h]
    have k₆ := mul_le_mul_of_nonneg_right k₅ k₃
    rw [stateError]
    linarith

/-- The term of the energy near the last site after the conjugation by the complete rows. -/
theorem right_state {L : List ι} (hL : L.Nodup) (h : ℕ) (hD : P.load L ≤ 1) (he : 1 ≤ e) (hn : (h+2)*e ≤ n+1) (hLn : L.length*e ≤ n+1) :
    ∃ X, EndEnergy η (P.short h n L) false ((h+1)*e) (endSize μ) (stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L) (E.energy L) X := by
  have hD₀ := P.load_nonneg L
  have hμ := E.size_nonneg
  have hen : e ≤ n+1 := (Nat.le_mul_of_pos_left e (Nat.succ_pos _)).trans hn
  obtain ⟨A,Z,hA,hr,hZ⟩ := E.outgoing_terms hL le_rfl
  obtain ⟨t₁,t₂,t₃⟩ := tail_le hD₀ hD h
  have hq := hA.sum_bound (by positivity) hD₀ hn
  let X := Train.herm (∑ k ∈ range (h+1), A k)
  let V : Joint Ω d (n+1) := (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))
  let q := P.load L^(h+1)/((h+1)! : ℝ)
  refine ⟨X,E.energy_herm L,Train.herm_star _,?_,(Train.herm_le _).trans (hq.2.trans (end_norm hμ hD₀ hD)),?_⟩
  · exact OnSites.smul (hq.1.add hq.1.star) _
  · have hu : Vᴴ*V = 1 := (list_unit L 0 (n+1)).2
    have hT := (rowMatrix_unit (T:=P.short h n L) 0 (n+1)).2
    have h₁ : energyBefore η n (n+1) = bondEnergy η univ := by
      rw [energyBefore]
      congr 1
      exact filter_true_of_mem fun b _ => by have := b.isLt; omega
    have h₂ := E.list_train hL (x:=n+1) hen hLn le_rfl
    rw [h₁] at h₂
    have h₃ : ‖rowMatrix (P.short h n L) 0 (n+1)-V‖ ≤ (n+1 : ℕ)*(2*q) := by
      have := (P.listRow (n+1) hL).close hD₀ h (Nat.zero_le (n+1)) le_rfl
      rwa [Nat.sub_zero] at this
    have h₄ : ‖turnBy (rowMatrix (P.short h n L) 0 (n+1)) (E.energy L)-turnBy V (E.energy L)‖ ≤ 2*((n+1 : ℕ)*(2*q))*((n+1 : ℕ)*(‖η.h‖+2*μ+1)) := by
      refine (turn_change hT hu).trans ?_
      have := E.energy_norm hD he hLn
      gcongr
    have h₅ : ‖X-E.outgoing (n+1) L‖ ≤ (L.map τ).sum+(P.load L+2*μ)*q := by
      refine (herm_near (E.outgoing_herm (n+1) L)).trans ?_
      rw [norm_sub_rev]
      exact (norm_sub_le_norm_sub_add_norm_sub (E.outgoing (n+1) L) Z _).trans (add_le_add (hZ hen) (hr h hn))
    have h₆ : turnBy (rowMatrix (P.short h n L) 0 (n+1)) (E.energy L)-cutEnergy η Ω X =
        (turnBy (rowMatrix (P.short h n L) 0 (n+1)) (E.energy L)-turnBy V (E.energy L))+(turnBy V (E.energy L)-(siteHom _ _ (bondEnergy η univ)+E.outgoing (n+1) L))-
          (X-E.outgoing (n+1) L) := by
      rw [cutEnergy]
      abel
    change ‖turnBy (rowMatrix (P.short h n L) 0 (n+1)) (E.energy L)-_‖ ≤ _
    rw [h₆]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₄ h₂)) h₅).trans ?_)
    have h₇ : (1:ℝ) ≤ ((n+1 : ℕ):ℝ)^2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
    have hη := norm_nonneg η.h
    have hq₀ : 0 ≤ P.load L^(h+1) := by positivity
    have h₈ : 2*((n+1 : ℕ)*(2*q))*((n+1 : ℕ)*(‖η.h‖+2*μ+1)) = (4*(‖η.h‖+2*μ)+4)*(n+1 : ℕ)^2*q := by ring
    have h₉ : (4*(‖η.h‖+2*μ)+4)*(n+1 : ℕ)^2*q ≤ (4*(‖η.h‖+2*μ)+4)*(n+1 : ℕ)^2*P.load L^(h+1) := by gcongr
    have h₀ : (P.load L+2*μ)*q ≤ (1+2*μ)*P.load L^(h+1) := by gcongr
    have h₀' : (1+2*μ)*P.load L^(h+1) ≤ (‖η.h‖+2*μ+1)*(n+1 : ℕ)^2*P.load L^(h+1) := by
      refine mul_le_mul_of_nonneg_right ?_ hq₀
      nlinarith
    rw [h₈,stateError]
    linarith

omit [Nonempty Ω] in
theorem _root_.Kpz.ThermalCorrected.EndEnergy.mono {T : Steps (Joint Ω d (n+1))} {b : Bool} {m : ℕ} {B t t' : ℝ} {F X : Joint Ω d (n+1)} (h : EndEnergy η T b m B t F X) (ht : t ≤ t') :
    EndEnergy η T b m B t' F X := ⟨h.herm,h.term,h.sites,h.norm,h.near.trans ht⟩

omit [Nonempty Ω] in
include E in
theorem error_nonneg (L : List ι) (hn : e ≤ n+1) : 0 ≤ (L.map τ).sum := List.sum_nonneg fun x hx => by
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp hx
  exact (norm_nonneg _).trans (E.train i (n+1) hn le_rfl)

omit [Nonempty Ω] in
include E in
theorem stateError_nonneg (h : ℕ) (L : List ι) (hn : e ≤ n+1) : 0 ≤ stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L := by
  have h₁ := E.error_nonneg L hn
  have h₂ := E.size_nonneg
  have h₃ := P.load_nonneg L
  rw [stateError]
  positivity

/-- The complete rows of a list with a bounded memory are close to the products of the rows. -/
theorem short_near {L : List ι} (hL : L.Nodup) (h : ℕ) (hD : P.load L ≤ 1) :
    ‖rowMatrix (P.short h n L) 0 (n+1)-(P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))‖ ≤ 2*(n+1 : ℕ)*P.load L^(h+1) := by
  have hD₀ := P.load_nonneg L
  have h₁ := (P.listRow (n+1) hL).close hD₀ h (Nat.zero_le (n+1)) le_rfl
  rw [Nat.sub_zero] at h₁
  refine h₁.trans ?_
  have h₂ := (tail_le hD₀ hD h).2.1
  calc _ ≤ ((n+1 : ℕ):ℝ)*(2*P.load L^(h+1)) := by gcongr
    _ = _ := by ring

end RegisterEnds

section Change
variable (η : Bond d)

/-- A small part on the later side is preserved when registers are inserted on the right of a list. -/
theorem SmallPart.insert (μ β : ℝ) (e h : ℕ) (he : 1 ≤ e) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ}
    {P : RegisterRows R d e γ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ) {D A : List ι} {t : ℝ}, (D++A).Nodup → P.load (D++A) ≤ 1 → (h+2)*e ≤ n+1 → (D++A).length*e ≤ n+1 →
      RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h D ≤ t → RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h (D++A) ≤ t →
      ∀ {N : ℕ} {pos : Fin N → ℕ} {g j : ℕ} {B κ ω σ : ℝ} {Y Q : Fin N → Joint Ω d (n+1)}, 0 ≤ B → 0 ≤ κ → 0 ≤ σ → 8*(|β| * t) ≤ σ^2 →
        (∀ x, pos x+((h+1)*e+j+1) ≤ n+1) → (∀ x, ‖Y x‖ ≤ B) → SmallPart (P.short h n D) (E.energy D) β false pos g B κ ω Y Q →
          ∃ Q', SmallPart (P.short h n (D++A)) (E.energy (D++A)) β false pos g B (c*(κ+(16*(|β| * t)+(1/q)^j+t)*(2*B))) (c*(ω+2*σ*(Real.sqrt N*B)))
            (fun x => turnBy (P.list (n+1) A 0 (n+1) : Joint Ω d (n+1))ᴴ (Y x)) Q' := by
  obtain ⟨c,hc,H⟩ := SmallPart.change η β (RegisterEnds.endSize μ) ((h+1)*e) hq
  refine ⟨c,hc,fun {n Ω ι} _ _ _ {R γ P τ} E {D A t} hL hD hn hLn ht ht' {N pos g j B κ ω σ Y Q} hB hκ hσ hσ' hpos hY hQ => ?_⟩
  have hDn : D.Nodup := (List.nodup_append.mp hL).1
  have hload : P.load (D++A) = P.load D+P.load A := P.load_append D A
  have hD₁ : P.load D ≤ P.load (D++A) := by linarith [P.load_nonneg A]
  have hlen : D.length*e ≤ n+1 := (Nat.mul_le_mul_right e (by rw [List.length_append]; omega)).trans hLn
  obtain ⟨X,hX⟩ := E.right_state hDn h (hD₁.trans hD) he hn hlen
  obtain ⟨X',hX'⟩ := E.right_state hL h hD he hn hLn
  let M := rowMatrix (P.short h n D) 0 (n+1)
  let M' := rowMatrix (P.short h n (D++A)) 0 (n+1)
  have hM := rowMatrix_unit (T:=P.short h n D) 0 (n+1)
  have hM' := rowMatrix_unit (T:=P.short h n (D++A)) 0 (n+1)
  let W := M'ᴴ*M
  have hW : Wᴴ*W = 1 := by
    calc Wᴴ*W = Mᴴ*(M'*M'ᴴ)*M := by simp only [W,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = 1 := by rw [hM'.1,Matrix.mul_one,hM.2]
  have hW' : W*Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hWS : sideRow (P.short h n (D++A)) false*W = auxHom Ω (Cfg d (n+1)) 1*sideRow (P.short h n D) false := by
    rw [map_one,Matrix.one_mul]
    change M'*(M'ᴴ*M) = M
    rw [← Matrix.mul_assoc,hM'.1,Matrix.one_mul]
  have h₁ := H (hX.mono ht) (hX'.mono ht') hW hW' (by rw [conjTranspose_one,Matrix.one_mul]) (by rw [conjTranspose_one,Matrix.one_mul]) hWS hκ hσ hσ'
    (fun x => by
      change (h+1)*e+j+1 ≤ n+1-pos x
      have := hpos x
      generalize (h+1)*e = m at this ⊢
      omega) hY hQ
  have hs₁ := RegisterEnds.short_near (P:=P) (n:=n) hDn h (hD₁.trans hD)
  have hs₂ := RegisterEnds.short_near (P:=P) (n:=n) hL h hD
  let V : Joint Ω d (n+1) := (P.list (n+1) A 0 (n+1) : Joint Ω d (n+1))
  let U : Joint Ω d (n+1) := (P.list (n+1) D 0 (n+1) : Joint Ω d (n+1))
  let U' : Joint Ω d (n+1) := (P.list (n+1) (D++A) 0 (n+1) : Joint Ω d (n+1))
  have hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1 := RegisterEnds.list_unit D 0 (n+1)
  have hV : V*Vᴴ = 1 ∧ Vᴴ*V = 1 := RegisterEnds.list_unit A 0 (n+1)
  have hU' : U' = U*V := congrArg Subtype.val (P.list_append (n+1) D A 0 (n+1))
  have hWV : ‖Vᴴ-W‖ ≤ 4*(n+1 : ℕ)*P.load (D++A)^(h+1) := by
    have k₁ : Vᴴ-W = (U'-M')ᴴ*U+M'ᴴ*(U-M) := by
      have k₂ : Vᴴ = U'ᴴ*U := by rw [hU',conjTranspose_mul,Matrix.mul_assoc,hU.2,Matrix.mul_one]
      rw [k₂,conjTranspose_sub]
      noncomm_ring
    have k₃ : ‖M'ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry hM'.2
    have k₄ : ‖(U'-M')ᴴ*U‖ ≤ 2*(n+1 : ℕ)*P.load (D++A)^(h+1)*1 := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_isometry hU.2) (norm_nonneg _) (by have := P.load_nonneg (D++A); positivity))
      rw [l2_opNorm_conjTranspose,norm_sub_rev]
      exact hs₂
    have k₅ : ‖M'ᴴ*(U-M)‖ ≤ 1*(2*(n+1 : ℕ)*P.load D^(h+1)) := by
      refine (norm_mul_le _ _).trans (mul_le_mul k₃ ?_ (norm_nonneg _) zero_le_one)
      rw [norm_sub_rev]
      exact hs₁
    have k₆ : P.load D^(h+1) ≤ P.load (D++A)^(h+1) := pow_le_pow_left₀ (P.load_nonneg D) hD₁ _
    rw [k₁]
    refine (norm_add_le _ _).trans ((add_le_add k₄ k₅).trans ?_)
    have k₇ : 2*((n+1 : ℕ):ℝ)*P.load D^(h+1) ≤ 2*((n+1 : ℕ):ℝ)*P.load (D++A)^(h+1) := by gcongr
    linarith
  have ht₀ : 4*(n+1 : ℕ)*P.load (D++A)^(h+1) ≤ t := by
    refine le_trans ?_ ht'
    have k₁ : (1:ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have k₂ : 0 ≤ P.load (D++A)^(h+1) := pow_nonneg (P.load_nonneg _) _
    have k₃ : 0 ≤ ((D++A).map τ).sum := E.error_nonneg _ (by have : e ≤ (h+2)*e := Nat.le_mul_of_pos_left e (Nat.succ_pos _); omega)
    have k₄ : ((n+1 : ℕ):ℝ) ≤ (n+1 : ℕ)^2 := by nlinarith
    have k₅ : 0 ≤ ‖η.h‖*((n+1 : ℕ)^2*P.load (D++A)^(h+1)) := by positivity
    have k₆ : 0 ≤ μ*((n+1 : ℕ)^2*P.load (D++A)^(h+1)) := mul_nonneg E.size_nonneg (by positivity)
    have k₇ := mul_le_mul_of_nonneg_right k₄ k₂
    have k₈ : 0 ≤ ((n+1 : ℕ):ℝ)^2*P.load (D++A)^(h+1) := by positivity
    rw [RegisterEnds.stateError]
    linarith
  have ht₁ : 0 ≤ t := by
    have := P.load_nonneg (D++A)
    exact (by positivity : 0 ≤ 4*((n+1 : ℕ):ℝ)*P.load (D++A)^(h+1)).trans ht₀
  refine ⟨_,((h₁.near (E.energy_herm _) (κ':=2*t*B) fun x => ?_).mono le_rfl le_rfl ?_ le_rfl)⟩
  · refine (turn_change (by rw [conjTranspose_conjTranspose]; exact hV.1) hW).trans ?_
    have := hWV.trans ht₀
    have k₁ := hY x
    gcongr
  · have k₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg ht₁ hB)
    have k₂ : c*(κ+(16*(|β| * t)+(1/q)^j+t)*(2*B)) = c*(κ+(16*(|β| * t)+(1/q)^j)*(2*B))+2*(c*(t*B)) := by ring
    rw [k₂]
    linarith

/-- A small part on the earlier side is preserved when the list of registers changes, also after a unitary matrix of the registers. -/
theorem SmallPart.relist (μ β : ℝ) (e h : ℕ) {q : ℝ} (hq : 1 < q) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ}
    {P : RegisterRows R d e γ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ) {D D' : List ι} {t : ℝ}, D.Nodup → D'.Nodup → P.load D ≤ 1 → P.load D' ≤ 1 → (h+2)*e ≤ n+1 →
      RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h D ≤ t → RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h D' ≤ t →
      ∀ {S : Mat Ω}, Sᴴ*S = 1 → ∀ {N : ℕ} {pos : Fin N → ℕ} {g j : ℕ} {B κ ω σ : ℝ} {Y Q : Fin N → Joint Ω d (n+1)}, 0 ≤ κ → 0 ≤ σ → 8*(|β| * t) ≤ σ^2 →
        (∀ x, (h+1)*e+j+1 ≤ pos x) → (∀ x, ‖Y x‖ ≤ B) → SmallPart (P.short h n D) (E.energy D) β true pos g B κ ω Y Q →
          SmallPart (P.short h n D') (E.energy D') β true pos g B (c*(κ+(16*(|β| * t)+(1/q)^j)*(2*B))) (c*(ω+2*σ*(Real.sqrt N*B)))
            (fun x => turnBy (auxHom Ω (Cfg d (n+1)) S) (Y x)) fun x => turnBy (auxHom Ω (Cfg d (n+1)) S) (Q x) := by
  obtain ⟨c,hc,H⟩ := SmallPart.change η β (RegisterEnds.endSize μ) ((h+1)*e) hq
  refine ⟨c,hc,fun {n Ω ι} _ _ _ {R γ P τ} E {D D' t} hL hL' hD hD' hn ht ht' {S} hS {N pos g j B κ ω σ Y Q} hκ hσ hσ' hpos hY hQ => ?_⟩
  have he : e ≤ n+1 := (Nat.le_mul_of_pos_left e (Nat.succ_pos _)).trans hn
  obtain ⟨X,hX⟩ := E.left_state hL h hD hn (E.error_nonneg D he)
  obtain ⟨X',hX'⟩ := E.left_state hL' h hD' hn (E.error_nonneg D' he)
  have hS' : S*Sᴴ = 1 := mul_eq_one_comm.mp hS
  have hA : (auxHom Ω (Cfg d (n+1)) S)ᴴ = auxHom Ω (Cfg d (n+1)) Sᴴ := conjTranspose_auxHom S
  refine H (hX.mono ht) (hX'.mono ht') (by rw [hA,← map_mul,hS,map_one]) (by rw [hA,← map_mul,hS',map_one]) hS hS' ?_ hκ hσ hσ' (fun x => hpos x) hY hQ
  change (1 : Joint Ω d (n+1))*_ = _*1
  rw [Matrix.one_mul,Matrix.mul_one]

end Change
end Kpz.ThermalCorrected
