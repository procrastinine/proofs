import Kpz.ThermalCorrected.EndExchange
import Kpz.ThermalCorrected.Conserve

/-!
# The energies before and after the rows of a word

The matrix of a word takes the energy with the terms of all registers at the first sites to an energy with small terms at both ends. The registers of the word leave their terms
at the last sites, and the terms of the other registers stay at the first sites. All end terms conserve the total charge.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker Nat
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {e n : ℕ} {c : ℝ} {P : RegisterRows R d e c} {η : Bond d} {τ : ι → ℝ} {μ : ℝ}

theorem adjoint_commute {σ : Type} [Fintype σ] [DecidableEq σ] {U F : Mat σ} (hu : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (h : Commute U F) : Commute Uᴴ F := by
  change Uᴴ*F = F*Uᴴ
  calc _ = Uᴴ*(F*U)*Uᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc F,hu.1,Matrix.mul_one]
    _ = Uᴴ*(U*F)*Uᴴ := by rw [h.eq]
    _ = _ := by rw [← Matrix.mul_assoc Uᴴ,hu.2,Matrix.one_mul]

theorem turn_commute {σ : Type} [Fintype σ] [DecidableEq σ] {U X F : Mat σ} (hu : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (h : Commute U F) (hX : Commute X F) : Commute (turnBy Uᴴ X) F := by
  rw [turnBy,conjTranspose_conjTranspose]
  exact ((adjoint_commute hu h).mul_left hX).mul_left h

namespace RegisterEnds
variable (E : RegisterEnds P η n τ μ)

theorem incoming_append (A B : List ι) : E.incoming (A++B) = E.incoming B+turnBy (P.list (n+1) B 0 (n+1) : Joint Ω d (n+1))ᴴ (E.incoming A) := by
  induction A with
  | nil =>
    change E.incoming B = E.incoming B+turnBy _ (0 : Joint Ω d (n+1))
    simp [turnBy]
  | cons i A ih =>
    rw [List.cons_append,incoming,ih,incoming,turnBy_add,add_assoc]
    congr 2
    rw [P.list_append,turnBy_comp,← conjTranspose_mul]
    rfl

theorem incoming_outside {L : List ι} {F : Mat Ω} (hF : F ∈ R.commutant L) : Commute (E.incoming L) (auxHom Ω (Cfg d (n+1)) F) := by
  induction L with
  | nil => exact Commute.zero_left _
  | cons i L ih =>
    have h₁ := R.commutant_cons hF
    have h₂ : Commute (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1)) (auxHom Ω (Cfg d (n+1)) F) := by
      rw [list_rows]
      exact (lifted_separate P 0 (n+1)).outside fun j hj => lifted_commutant P 0 (n+1) j fun l hl X => by cases List.mem_singleton.mp hl; exact h₁ j hj X
    exact (ih h₁).add_left (turn_commute (list_unit L 0 (n+1)) h₂ (extendStar_commutes _ _ _ fun X => hF i List.mem_cons_self X))

/-- The rows of a list and a matrix that restores the order take the energy of all registers to an energy with terms at both ends. -/
theorem split_train {W : Mat Ω} (hW : Wᴴ*W = 1) {D M N : List ι} (hN : N.Nodup) (hn : e ≤ n+1) (hw : N.length*e ≤ n+1) {δ : ℝ}
    (hδ : ‖auxHom Ω (Cfg d (n+1)) W*E.incoming D-E.incoming (M++N)*auxHom Ω (Cfg d (n+1)) W‖ ≤ δ) :
    ‖(P.list (n+1) N 0 (n+1) : Joint Ω d (n+1))*auxHom Ω (Cfg d (n+1)) W*E.energy D-
      (siteHom _ _ (bondEnergy η univ)+(E.incoming M+E.outgoing (n+1) N))*((P.list (n+1) N 0 (n+1) : Joint Ω d (n+1))*auxHom Ω (Cfg d (n+1)) W)‖ ≤ δ+(N.map τ).sum := by
  let S := auxHom Ω (Cfg d (n+1)) W
  let U : Joint Ω d (n+1) := (P.list (n+1) N 0 (n+1) : Joint Ω d (n+1))
  let H := siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)
  let X := E.incoming D
  let Xr := E.incoming M
  let Xm := E.incoming N
  let O := E.outgoing (n+1) N
  have hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1 := list_unit N 0 (n+1)
  have hS : ‖S‖ ≤ 1 := (aux_norm_le _).trans (norm_isometry (hW))
  have h₁ : energyBefore η n (n+1) = bondEnergy η univ := by
    rw [energyBefore]
    congr 1
    exact filter_true_of_mem fun b _ => by have := b.isLt; omega
  have h₂ : ‖turnBy U (H+Xm)-(H+O)‖ ≤ (N.map τ).sum := by
    have := E.list_train hN (x:=n+1) hn hw le_rfl
    rwa [h₁] at this
  rw [E.incoming_append] at hδ
  have hδ' : ‖S*X-(Xm+turnBy Uᴴ Xr)*S‖ ≤ δ := hδ
  have hSH : S*H = H*S := aux_site_comm _ _
  have e₁ : U*S*(H+X)-(H+(Xr+O))*(U*S) = U*(S*X-(Xm+turnBy Uᴴ Xr)*S)+(turnBy U (H+Xm)-(H+O))*(U*S) := by
    have k₁ : U*((Xm+turnBy Uᴴ Xr)*S) = U*Xm*S+Xr*(U*S) := by
      rw [turnBy,conjTranspose_conjTranspose]
      calc _ = U*Xm*S+(U*Uᴴ)*Xr*(U*S) := by simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
        _ = _ := by rw [hU.1,Matrix.one_mul]
    have k₂ : turnBy U (H+Xm)*(U*S) = U*H*S+U*Xm*S := by
      rw [turnBy]
      calc _ = U*(H+Xm)*(Uᴴ*U)*S := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU.2,Matrix.mul_one,Matrix.mul_add,Matrix.add_mul]
    have k₃ : U*S*(H+X) = U*H*S+U*(S*X) := by
      rw [Matrix.mul_add,Matrix.mul_assoc U S H,hSH]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_sub,k₁,Matrix.sub_mul,k₂,k₃]
    simp only [Matrix.add_mul]
    abel
  change ‖U*S*(H+X)-(H+(Xr+O))*(U*S)‖ ≤ _
  rw [e₁]
  have n₁ := norm_isometry hU.2
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n₁).trans hδ'))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le _ _).trans (mul_le_one₀ n₁ (norm_nonneg _) hS))).trans h₂)))

/-- The energy of all registers is taken to the energy with the terms of the word at the last sites. -/
theorem carry_train {V : Network HalfSpin.rows} {L : List (List ι)} (hL : L.flatten.Nodup) (w : Word L) (hn : e ≤ n+1) (hw : (Word.moved L w).length*e ≤ n+1) {δ : ℝ}
    (hδ : ‖auxHom Ω (Cfg d (n+1)) (R.arrange V L w)*E.incoming L.flatten-E.incoming (Word.rest L w++Word.moved L w)*auxHom Ω (Cfg d (n+1)) (R.arrange V L w)‖ ≤ δ) :
    ‖carry P V n L w*E.energy L.flatten-(siteHom _ _ (bondEnergy η univ)+(E.incoming (Word.rest L w)+E.outgoing (n+1) (Word.moved L w)))*carry P V n L w‖ ≤ δ+((Word.moved L w).map τ).sum :=
  E.split_train (R.arrange_unit V hL w) (List.nodup_append.mp (Word.nodup hL w)).2.1 hn hw hδ

/-- The sum of a one-site operator over the chain. -/
def siteSum (α : Type) [Fintype α] [DecidableEq α] (d m : ℕ) (q : One d) : Joint α d m := siteHom α (Cfg d m) (∑ j : Fin m, loc j q)

omit [NeZero d] [Fintype Ω] [DecidableEq Ω] in
/-- A local operator that nearly conserves a charge is close to a local operator that conserves it. -/
theorem charge_local {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} {X X₀ : Joint α d m} {S : Finset (Fin m)} (hX : OnSites S X) (hh : Xᴴ = X) {B δ : ℝ} (hB : ‖X‖ ≤ B) (hδ : ‖X-X₀‖ ≤ δ)
    {q : One d} (hq : qᴴ = q) {T : Mat α} (hT : Tᴴ = T) (h₀ : Commute X₀ (auxHom α (Cfg d m) T+siteSum α d m q))
    {D : Joint α d m} (hD : Commute X D) (hCD : Commute (auxHom α (Cfg d m) T+siteSum α d m q) D) :
    ∃ Y : Joint α d m, OnSites S Y ∧ Yᴴ = Y ∧ ‖Y‖ ≤ B ∧ ‖Y-X₀‖ ≤ δ ∧ Commute Y (auxHom α (Cfg d m) T+siteSum α d m q) ∧ Commute Y D := by
  let C := auxHom α (Cfg d m) T+siteHom α (Cfg d m) (∑ j ∈ S, loc j q)
  let C' := siteHom α (Cfg d m) (∑ j ∈ Sᶜ, loc j q)
  have hs (A : Finset (Fin m)) : (siteHom α (Cfg d m) (∑ j ∈ A, loc j q))ᴴ = siteHom α (Cfg d m) (∑ j ∈ A, loc j q) := by
    rw [conjTranspose_siteHom,conjTranspose_sum]
    simp only [conjTranspose_loc,hq]
  have ha : (auxHom α (Cfg d m) T)ᴴ = auxHom α (Cfg d m) T := by rw [conjTranspose_auxHom,hT]
  have hon (j : Fin m) (hj : j ∈ S) : OnSites S (siteHom α (Cfg d m) (loc j q)) := by
    rw [siteHom_loc_eq_sum]
    exact OnSites.sum _ fun a _ => OnSites.sum _ fun b _ => (OnSites.unit hj a b).smul _
  have hin : OnSites S C := (OnSites.aux T).add (by rw [map_sum]; exact OnSites.sum _ hon)
  have hout {Z : Joint α d m} (hZ : OnSites S Z) : Commute C' Z := by
    simp only [C']
    rw [map_sum]
    exact Commute.sum_left _ _ _ fun j hj => (SU_comm_siteHom (hZ j (mem_compl.mp hj)) q).symm
  have e : auxHom α (Cfg d m) T+siteSum α d m q = C+C' := by
    simp only [C,C',siteSum]
    rw [add_assoc,← map_add,sum_add_sum_compl]
  rw [e] at h₀ hCD ⊢
  refine conserve_local hX hh hB hδ ?_ hin ?_ (hout hin).symm (hout hX) h₀ hD hCD
  · rw [conjTranspose_add,conjTranspose_add,ha,hs,hs]
  · rw [conjTranspose_add,ha,hs]

/-- The rows and the terms at the first sites conserve a charge of the registers and the chain. -/
structure Conserves (q : One d) (s : ∀ i, Mat (SymIdx 2 (R.size i))) : Prop where
  row : ∀ i, Commute (rowMatrix (P.steps i (n+1)) 0 (n+1)) (auxHom _ (Cfg d (n+1)) (s i)+siteSum _ d (n+1) q)
  enter : ∀ i, Commute (E.enter i) (auxHom _ (Cfg d (n+1)) (s i)+siteSum _ d (n+1) q)

variable (R) in
/-- The charge of the registers of a list. -/
def listCharge (s : ∀ i, Mat (SymIdx 2 (R.size i))) (L : List ι) : Mat Ω := (L.map fun i => R.put i (s i)).sum

omit [NeZero d] in
theorem listCharge_herm {s : ∀ i, Mat (SymIdx 2 (R.size i))} (hs : ∀ i, (s i)ᴴ = s i) (L : List ι) : (listCharge R s L)ᴴ = listCharge R s L := by
  induction L with
  | nil => exact conjTranspose_zero
  | cons i L ih =>
    have h₁ : (R.put i (s i))ᴴ = R.put i (s i) := by rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,hs]
    change (R.put i (s i)+listCharge R s L)ᴴ = R.put i (s i)+listCharge R s L
    rw [conjTranspose_add,h₁,ih]

omit [NeZero d] in
theorem listCharge_commutant {s : ∀ i, Mat (SymIdx 2 (R.size i))} {L D : List ι} (h : ∀ i ∈ L, i ∉ D) : listCharge R s L ∈ R.commutant D := fun j hj X => by
  refine Commute.list_sum_right _ _ fun F hF => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hF
  exact R.apart j i (fun hh => h i hi (hh ▸ hj)) X (s i)

variable {q : One d} {s : ∀ i, Mat (SymIdx 2 (R.size i))} {E}

/-- The lift of a conserving operator of one register. -/
theorem lift_charge {i : ι} {X : Joint (SymIdx 2 (R.size i)) d (n+1)} (h : Commute X (auxHom _ (Cfg d (n+1)) (s i)+siteSum _ d (n+1) q)) {F : Mat Ω} (hF : F ∈ R.commutant [i]) :
    Commute (extendStar (Cfg d (n+1)) (R.put i) X) (auxHom Ω (Cfg d (n+1)) (R.put i (s i)+F)+siteSum Ω d (n+1) q) := by
  have h₁ := h.map (extendStar (Cfg d (n+1)) (R.put i))
  rw [map_add,extendStar_aux,siteSum,extendStar_site] at h₁
  have h₂ : Commute (extendStar (Cfg d (n+1)) (R.put i) X) (auxHom Ω (Cfg d (n+1)) F) := extendStar_commutes _ _ _ fun Y => hF i (List.mem_singleton.mpr rfl) Y
  rw [map_add,add_right_comm]
  exact h₁.add_right h₂

theorem Conserves.list (H : E.Conserves q s) {L : List ι} (hL : L.Nodup) {F : Mat Ω} (hF : F ∈ R.commutant L) :
    Commute (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1)) (auxHom Ω (Cfg d (n+1)) (listCharge R s L+F)+siteSum Ω d (n+1) q) := by
  rw [list_rows]
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨G,hG,e⟩ : ∃ G ∈ R.commutant [i], listCharge R s L = R.put i (s i)+G := by
    clear hF hx
    induction L with
    | nil => exact absurd hi List.not_mem_nil
    | cons j L ih =>
      obtain ⟨hj,hL'⟩ := List.nodup_cons.mp hL
      by_cases hij : i = j
      · subst hij
        exact ⟨listCharge R s L,listCharge_commutant fun l hl hh => hj (by cases List.mem_singleton.mp hh; exact hl),rfl⟩
      · obtain ⟨G,hG,e⟩ := ih hL' ((List.mem_cons.mp hi).resolve_left hij)
        refine ⟨R.put j (s j)+G,fun l hl X => (R.put_commutant (i:=j) (L:=[i]) (by simpa using Ne.symm hij) (s j) l hl X).add_right (hG l hl X),?_⟩
        change R.put j (s j)+listCharge R s L = _
        rw [e]
        abel
  rw [e,add_assoc]
  exact lift_charge (H.row i) fun l hl X => (hG l hl X).add_right (by cases List.mem_singleton.mp hl; exact hF i hi X)

theorem Conserves.incoming (H : E.Conserves q s) {L : List ι} (hL : L.Nodup) {F : Mat Ω} (hF : F ∈ R.commutant L) :
    Commute (E.incoming L) (auxHom Ω (Cfg d (n+1)) (listCharge R s L+F)+siteSum Ω d (n+1) q) := by
  induction L generalizing F with
  | nil => exact Commute.zero_left _
  | cons i L ih =>
    obtain ⟨hi,hL'⟩ := List.nodup_cons.mp hL
    have hF' := R.commutant_cons hF
    have e : listCharge R s (i::L)+F = listCharge R s L+(R.put i (s i)+F) := by
      change R.put i (s i)+listCharge R s L+F = _
      abel
    have hG : R.put i (s i)+F ∈ R.commutant L := fun l hl X => (R.put_commutant hi (s i) l hl X).add_right (hF' l hl X)
    have h₁ := ih hL' hG
    have h₂ := H.list hL' hG
    have h₃ : Commute (extendStar (Cfg d (n+1)) (R.put i) (E.enter i)) (auxHom Ω (Cfg d (n+1)) (listCharge R s (i::L)+F)+siteSum Ω d (n+1) q) := by
      change Commute _ (auxHom Ω (Cfg d (n+1)) (R.put i (s i)+listCharge R s L+F)+siteSum Ω d (n+1) q)
      rw [add_assoc]
      refine lift_charge (H.enter i) fun l hl X => ?_
      cases List.mem_singleton.mp hl
      exact (listCharge_commutant (D:=[i]) (fun j hj hh => hi (by cases List.mem_singleton.mp hh; exact hj)) i List.mem_cons_self X).add_right (hF i List.mem_cons_self X)
    rw [e] at h₃ ⊢
    exact h₁.add_left (turn_commute (list_unit L 0 (n+1)) h₂ h₃)

variable [Nonempty Ω]

/-- The term at the first sites is close to an operator near the first site that conserves the charge. -/
theorem Conserves.left_local (H : E.Conserves q s) (hq : qᴴ = q) (hs : ∀ i, (s i)ᴴ = s i) {L : List ι} (hL : L.Nodup) (h : ℕ) (hD : P.load L ≤ 1) (hn : (h+2)*e ≤ n+1) (hτ : 0 ≤ (L.map τ).sum) :
    ∃ X, Xᴴ = X ∧ OnSites (between (n+1) 0 ((h+1)*e)) X ∧ ‖X‖ ≤ endSize μ ∧ ‖X-E.incoming L‖ ≤ stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L ∧
      Commute X (auxHom Ω (Cfg d (n+1)) (listCharge R s L)+siteSum Ω d (n+1) q) := by
  obtain ⟨X,hX⟩ := E.left_state hL h hD hn hτ
  have h₁ : ‖X-E.incoming L‖ ≤ stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L := by
    refine le_trans (le_of_eq ?_) hX.near
    have e₁ : turnBy (sideRow (P.short h n L) true) (E.energy L)-cutEnergy η Ω X = -(X-E.incoming L) := by
      change turnBy (1 : Joint Ω d (n+1)) (E.energy L)-_ = _
      rw [turn_one,energy,cutEnergy]
      abel
    rw [e₁,norm_neg]
  have h₂ : Commute (E.incoming L) (auxHom Ω (Cfg d (n+1)) (listCharge R s L)+siteSum Ω d (n+1) q) := by
    have := H.incoming hL (F:=0) fun _ _ _ => Commute.zero_right _
    rwa [add_zero] at this
  obtain ⟨Y,h₃,h₄,h₅,h₆,h₇,-⟩ := charge_local (S:=between (n+1) 0 ((h+1)*e)) hX.sites hX.term hX.norm h₁ hq (listCharge_herm hs L) h₂ (Commute.zero_right _) (Commute.zero_right _)
  exact ⟨Y,h₄,h₃,h₅,h₆,h₇⟩

/-- The term at the last sites is close to an operator near the last site that uses only the registers of the list. -/
theorem right_local {L : List ι} (hL : L.Nodup) (h : ℕ) (hD : P.load L ≤ 1) (he : 1 ≤ e) (hn : (h+2)*e ≤ n+1) (hτ : 0 ≤ (L.map τ).sum) :
    ∃ X, Xᴴ = X ∧ OnSites (between (n+1) (n+1-(h+1)*e) (n+1)) X ∧ ‖X‖ ≤ endSize μ ∧ ‖X-E.outgoing (n+1) L‖ ≤ stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L ∧
      ∀ F ∈ R.commutant L, Commute X (auxHom Ω (Cfg d (n+1)) F) := by
  have hD₀ := P.load_nonneg L
  have hμ := E.size_nonneg
  have hen : e ≤ n+1 := (Nat.le_mul_of_pos_left e (Nat.succ_pos _)).trans hn
  obtain ⟨A,Z₀,hA,hr,hZ⟩ := E.outgoing_terms hL le_rfl
  obtain ⟨t₁,t₂,t₃⟩ := tail_le hD₀ hD h
  have hq := hA.sum_bound (by positivity) hD₀ hn
  refine ⟨Train.herm (∑ k ∈ range (h+1), A k),Train.herm_star _,OnSites.smul (hq.1.add hq.1.star) _,(Train.herm_le _).trans (hq.2.trans (end_norm hμ hD₀ hD)),?_,?_⟩
  · refine (herm_near (E.outgoing_herm (n+1) L)).trans ?_
    rw [norm_sub_rev]
    let q := P.load L^(h+1)
    have hq₀ : 0 ≤ q := pow_nonneg hD₀ _
    have k₁ : P.load L^(h+1)/((h+1)! : ℝ) ≤ q := div_le_self hq₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
    have k₂ : ‖E.outgoing (n+1) L-∑ k ∈ range (h+1), A k‖ ≤ (L.map τ).sum+(1+2*μ)*q :=
      (norm_sub_le_norm_sub_add_norm_sub _ Z₀ _).trans (add_le_add (hZ hen) ((hr h hn).trans (mul_le_mul (by linarith) k₁ (by positivity) (by positivity))))
    refine k₂.trans ?_
    rw [stateError]
    have k₃ : (1:ℝ) ≤ ((n+1 : ℕ):ℝ)^2 := one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have k₄ : 1+2*μ ≤ (5*(‖η.h‖+2*μ)+5)*((n+1 : ℕ):ℝ)^2 := by
      have : 0 ≤ ‖η.h‖ := norm_nonneg _
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) k₃)
      linarith
    push_cast at k₄ ⊢
    exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right k₄ hq₀)
  · intro F hF
    let Z := ∑ k ∈ range (h+1), A k
    have hc (G : Mat Ω) (hG : G ∈ R.commutant L) : Commute Z (auxHom Ω (Cfg d (n+1)) G) := Commute.sum_left _ _ _ fun k _ => hA.outside k G hG
    have hF' : Fᴴ ∈ R.commutant L := fun i hi X => by
      have h₁ := (hF i hi Xᴴ).star_star
      rwa [← map_star,star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_conjTranspose] at h₁
    have h₂ : Commute Zᴴ (auxHom Ω (Cfg d (n+1)) F) := by
      have h₃ := (hc _ hF').star_star
      rwa [star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_auxHom,conjTranspose_conjTranspose] at h₃
    exact ((hc F hF).add_left h₂).smul_left _

omit [Nonempty Ω] in
theorem free_energy (η : Bond d) (n : ℕ) : free η Ω n = siteHom Ω (Cfg d (n+1)) (bondEnergy η univ) := by rw [free,HZ_all]

/-- Changing the end terms changes the train identity by the same amount. -/
theorem train_replace {σ : Type} [Fintype σ] [DecidableEq σ] {U A X X' O O' : Mat σ} (hU : ‖U‖ ≤ 1) {δ a b : ℝ} (h : ‖U*(A+X)-(A+O)*U‖ ≤ δ) (hX : ‖X'-X‖ ≤ a) (hO : ‖O'-O‖ ≤ b) :
    ‖U*(A+X')-(A+O')*U‖ ≤ δ+a+b := by
  have e : U*(A+X')-(A+O')*U = (U*(A+X)-(A+O)*U)+U*(X'-X)-(O'-O)*U := by noncomm_ring
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hU).trans hX))))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hU).trans hO)))

end RegisterEnds
end Kpz.ThermalCorrected
