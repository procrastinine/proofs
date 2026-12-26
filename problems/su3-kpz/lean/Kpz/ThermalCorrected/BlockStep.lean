import Kpz.ThermalCorrected.RowExchange

/-!
# The average over one block of registers

The registers of a block have the same size. The average over the number of registers that are used gives an observable of the same form. The operators on the registers
are the averaged operators of the network of spin registers.
-/

noncomputable section
open Matrix hiding scalar
open Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Symmetric
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Registers
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) (X : Network HalfSpin.rows)

/-- The averaged operators on the registers, for one site that carries a doublet. -/
def amplitude (Q : Mat (Cfg 2 1)) (L : List (List ι)) (i l : Fin 2) : Mat Ω := cell (X.raw Q (L.map (List.map R.slot))) l i

theorem across_amplitude (Q : Mat (Cfg 2 1)) (L : List (List ι)) : across (R.amplitude X Q L) = cell (X.raw Q (L.map (List.map R.slot))) := rfl

/-- One more block averages the operators. -/
theorem amplitude_cons [Nonempty Ω] {z : ℝ} (hz : X.u = z⁻¹) (Q : Mat (Cfg 2 1)) {B : List ι} {L : List (List ι)} (h : (B++L.flatten).Nodup)
    (hT : ∀ j : Fin B.length, (B.drop (B.length-j)).Nodup) (i l : Fin 2) :
    R.amplitude X Q (B::L) i l = ∑ j : Fin B.length, (((B.length:ℝ)⁻¹:ℝ):ℂ)•R.next X z L.flatten (B.drop (B.length-j)) (hT j) (R.amplitude X Q L) i l := by
  have hBA : ∀ x ∈ B, x ∉ L.flatten := fun x hx hh => (List.nodup_append.mp h).2.2 x hx x hh rfl
  have e₁ : X.raw Q ((B::L).map (List.map R.slot)) = Network.avg B.length (X.descTerm (L.flatten.map R.slot) (B.map R.slot) (X.raw Q (L.map (List.map R.slot)))) := by
    rw [List.map_cons]
    change X.desc _ _ _ = _
    rw [Network.desc,List.length_map,← List.map_flatten]
  have e₂ : R.amplitude X Q (B::L) i l = ∑ j ∈ range B.length, (((B.length:ℝ)⁻¹:ℝ):ℂ)•cell (X.descTerm (L.flatten.map R.slot) (B.map R.slot) (X.raw Q (L.map (List.map R.slot))) j) l i := by
    rw [amplitude,e₁,Network.avg,map_smul,map_sum,Matrix.smul_apply,Matrix.sum_apply,Finset.smul_sum]
    push_cast
    rfl
  rw [e₂,Finset.sum_range fun j => (((B.length:ℝ)⁻¹:ℝ):ℂ)•cell (X.descTerm (L.flatten.map R.slot) (B.map R.slot) (X.raw Q (L.map (List.map R.slot))) j) l i]
  refine sum_congr rfl fun j _ => ?_
  rw [R.cell_term hz hBA _ _ (hT j),scalar_star,scalar_right,scalar_left]
  rfl

end Registers

section Step
variable {d m : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ) (C : ℝ)
  {η ξ : Bond d} {S : Cartesian (One d)} (β : ℝ) (hη : FlowPair η ξ S) (hS : Spins S S₁ S₂)
include hη hS

/-- The form of an observable at a cut after the insertion of registers, before the order is restored. -/
theorem tail_step (hC : 0 ≤ C) {e : ℕ} (hw : 2*((h+2)*e)+1 ≤ m) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} (P : RegisterRows R d e γ) {z : ℝ} {n : ℕ} {A T : List ι} (hAT : (A++T).Nodup),
      (A ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z A (List.nodup_append.mp hAT).1) (P.short h n A) ((h+2)*e)) →
      (T ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z T (List.nodup_append.mp hAT).2.1) (P.short h n T) ((h+2)*e)) →
      R.weight z T ≤ 1 → P.load (A++T) ≤ 1 → ∀ {c r ρ g : ℕ} {N μ a u P₀ κ : ℝ} {O : Fin 2 → Fin 2 → Mat Ω} {E Y : Joint Ω d (n+1)},
        CutForm 64 h η ξ S β (R.rotor z A (List.nodup_append.mp hAT).1) (P.short h n A) c r ρ g N μ a u P₀ O E Y → R.weight z A^h ≤ κ → R.weight z (A++T)^h ≤ κ →
        (∀ i l, O i l ∈ R.commutant T) → R.Free T Y → r+m+2 ≤ ρ → ρ+(h+2)*e+m ≤ c → c+2+ρ+g+(h+2)*e ≤ n+1 →
        ∃ O' E' Y', CutForm 64 h η ξ S β (R.rotor z (A++T) hAT) (P.short h n (A++T)) c r ρ (g+3*((h+2)*e)) (4*N) (4*μ) (4*a+(5120*R.weight z T+4*κ)*μ)
            (u+A₀^(ρ+g+(h+2)*e+1)*(a+(R.weight z T+κ)*μ)) (P₀+A₀*N) O' E' Y' ∧
          ‖Y'-turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ Y‖ ≤ 16*(n+1 : ℕ)*P.load (A++T)^(h+1)*‖Y‖ := by
  obtain ⟨A₀,hA₀,K⟩ := list_insert W₁ W₂ W h C β hη hS hC hw
  refine ⟨A₀,hA₀,fun {Ω ι} _ _ _ {R γ} P {z n A T} hAT FA FT hwT hl {c r ρ g N μ a u P₀ κ O E Y} Z hκ hκ' hO hY hr hρ hc => ?_⟩
  obtain ⟨hA,hT,hAT'⟩ := List.nodup_append.mp hAT
  have hTA (i : ι) (hi : i ∈ T) : i ∉ A := fun hh => hAT' i hh i hi rfl
  have hAT₁ (i : ι) (hi : i ∈ A) : i ∉ T := fun hh => hAT' i hi i hh rfl
  let lam := P.load (A++T)
  let q : ℝ := 2*(n+1 : ℕ)*lam^(h+1)
  let w := (h+2)*e
  let G' := R.rotor z T hT
  have hlam : lam = P.load A+P.load T := P.load_append A T
  have l₁ := P.load_nonneg A
  have l₂ := P.load_nonneg T
  have hq (L : List ι) (hL : L.Nodup) (hL' : P.load L ≤ lam) {y : ℕ} (hy : y ≤ n+1) : ‖rowMatrix (P.short h n L) 0 y-(P.list (n+1) L 0 y : Joint Ω d (n+1))‖ ≤ q := by
    refine (short_close P h hL (hL'.trans hl) hy).trans ?_
    have := P.load_nonneg L
    simp only [q]
    gcongr
  have hrow (T : Steps (Joint Ω d (n+1))) (x : ℕ) : (rowMatrix T 0 x : Joint Ω d (n+1))*(rowMatrix T 0 x)ᴴ = 1 ∧ (rowMatrix T 0 x)ᴴ*(rowMatrix T 0 x : Joint Ω d (n+1)) = 1 :=
    rowMatrix_unit 0 x
  let O' : Fin 2 → Fin 2 → Mat Ω := fun i l => turned (G'.at' 0) (across O) l i
  obtain ⟨E₁,h₁,h₂,h₃,h₄⟩ := K P hAT FA FT Z hκ hO hY hr hρ hc
  have hb (i l : Fin 2) := turned_bounds (g:=G'.at' 0) (Z:=across O) (fun i j => G'.entry_norm i j) (fun l i => Z.entry i l) (fun l i => Z.size i l) l i
  have h1 (X : Mat Ω) : turnBy (1 : Mat Ω) X = X := turn_one X
  have hdr : ∀ i l, wobble 64 h (R.rotor z (A++T) hAT) (turnBy (1 : Mat Ω) (O' i l)) ≤ 4*a+(5120*R.weight z T+4*κ)*μ := by
    intro i l
    rw [h1]
    have k₁ : Rotor.drift (O' i l) ((R.rotor z (A++T) hAT).at' 0) ≤ 4*a+80*(64*R.weight z T)*μ := by
      refine R.drift_insert hAT hwT (fun l i => hO i l) (fun l i => ?_) (fun l i => Z.size i l) l i
      exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (R.weight_nonneg z A) _) (normalizedHS_nonneg _))).trans (Z.drift i l)
    have k₂ : R.weight z (A++T)^h*normalizedHS (O' i l) ≤ κ*(4*μ) :=
      mul_le_mul hκ' (hb i l).2 (normalizedHS_nonneg _) ((pow_nonneg (R.weight_nonneg z A) h).trans hκ)
    rw [wobble]
    linarith
  have hM : (rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ))ᴴ*(rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ)) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (rowMatrix (P.short h n A) 0 (c-ρ)),(hrow _ _).2,Matrix.one_mul,(hrow _ _).2]
  have hu (V : unitary (Joint Ω d (n+1))) : ‖(V : Joint Ω d (n+1))‖ ≤ 1 := norm_isometry (Unitary.coe_star_mul_self V)
  have hrel : ‖rowMatrix (P.short h n (A++T)) 0 (c-ρ)*auxHom Ω (Cfg d (n+1)) (1 : Mat Ω)-
      auxHom Ω (Cfg d (n+1)) (1 : Mat Ω)*(rowMatrix (P.short h n []) 0 (c-ρ)*(rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ)))‖ ≤ q+(q+q) := by
    rw [map_one,Matrix.mul_one,Matrix.one_mul,short_nil,Matrix.one_mul]
    have k₁ := product_near (norm_isometry (hrow (P.short h n A) (c-ρ)).2) (hu (P.list (n+1) T 0 (c-ρ))) (hq A hA (by linarith) (show c-ρ ≤ n+1 by omega)) (hq T hT (by linarith) (show c-ρ ≤ n+1 by omega))
    have k₂ := hq (A++T) hAT le_rfl (show c-ρ ≤ n+1 by omega)
    rw [P.list_append] at k₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k₂ ?_)
    rw [norm_sub_rev]
    exact k₁
  have hnil (x : ℕ) (X : Joint Ω d (n+1)) : Commute (rowMatrix (P.short h n []) 0 x) X := by rw [short_nil]; exact Commute.one_left X
  obtain ⟨E₂,Y₂,h₅,h₆,-⟩ := form_reorder (R.rotor z (A++T) hAT) ((P.listRow (n+1) List.nodup_nil).system w) hM h₁ h₂ (by omega) (by omega) (by omega)
    (hnil _ _) (fun i l => hnil _ _) (V:=1) (by rw [conjTranspose_one,Matrix.one_mul]) hrel
    (fun i l => (hb i l).1) (fun i l => (hb i l).2) hdr h₃ h₄
  refine ⟨fun i l => turnBy (1 : Mat Ω) (O' i l),E₂,Y₂,?_,?_⟩
  · rw [show g+3*w = g+2*w+w by ring]
    exact h₅
  · let Y₁ := turnBy (rowMatrix (P.short h n T) 0 (n+1))ᴴ Y
    have k₁ : ‖Y₁‖ = ‖Y‖ := turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact (hrow _ _).1) Y
    have k₂ : ‖Y₁-turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ Y‖ ≤ 2*q*‖Y‖ := by
      refine (turn_change (by rw [conjTranspose_conjTranspose]; exact (hrow _ _).1) (by rw [conjTranspose_conjTranspose]; exact (RegisterEnds.list_unit (P:=P) (n:=n) T 0 (n+1)).1)).trans ?_
      rw [← conjTranspose_sub,l2_opNorm_conjTranspose]
      have := hq T hT (by linarith) (le_refl (n+1))
      gcongr
    rw [map_one,turn_one,k₁] at h₆
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ Y₁ _
      _ ≤ _ := add_le_add h₆ k₂
      _ = _ := by simp only [q,lam]; ring

/-- The form of an observable at a cut after the average over a block of registers. -/
theorem block_step (hC : 0 ≤ C) {e : ℕ} (hw : 2*((h+2)*e)+1 ≤ m) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} (P : RegisterRows R d e γ) {z : ℝ} {X : Network HalfSpin.rows}, X.u = z⁻¹ →
      ∀ {n : ℕ} {B A : List ι} (hD : (B++A).Nodup) (hA : A.Nodup), B ≠ [] →
      (A ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z A hA) (P.short h n A) ((h+2)*e)) →
      (∀ T (hT : T.Nodup), T <:+ B → T ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z T hT) (P.short h n T) ((h+2)*e)) →
      R.weight z B ≤ 1 → P.load (B++A) ≤ 1 → ∀ {c r ρ g : ℕ} {N μ a u P₀ κ ε : ℝ} {O : Fin 2 → Fin 2 → Mat Ω} {E Y : Joint Ω d (n+1)},
        CutForm 64 h η ξ S β (R.rotor z A hA) (P.short h n A) c r ρ g N μ a u P₀ O E Y → R.weight z A^h ≤ κ → R.weight z (B++A)^h ≤ κ →
        (∀ L : List ι, (∀ i ∈ L, i ∉ A) → (∀ i l, O i l ∈ R.commutant L) ∧ R.Free L Y) →
        (∀ T, T <:+ B → Exchanged (R.sort X A T) (P.list (n+1) A 0 (c-ρ) : Joint Ω d (n+1)) (P.list (n+1) T 0 (c-ρ) : Joint Ω d (n+1)) ε) →
        r+m+2 ≤ ρ → ρ+(h+2)*e+m ≤ c → c+2+ρ+g+(h+2)*e ≤ n+1 → (hT : ∀ j : Fin B.length, (B.drop (B.length-j)).Nodup) →
        let p : ℂ := (((B.length:ℝ)⁻¹:ℝ):ℂ)
        let O' : Fin 2 → Fin 2 → Mat Ω := fun i l => ∑ j : Fin B.length, p•R.next X z A (B.drop (B.length-j)) (hT j) O i l
        ∃ E' Y', CutForm 64 h η ξ S β (R.rotor z (B++A) hD) (P.short h n (B++A)) c r ρ (g+3*((h+2)*e)) (4*N) (4*μ) (4*a+(5120*R.weight z B+4*κ)*μ)
            (u+A₀^(ρ+g+(h+2)*e+1)*(a+(R.weight z B+κ)*μ)) (P₀+A₀*N) O' E' Y' ∧
          (∀ L : List ι, (∀ i ∈ L, i ∉ B++A) → (∀ i l, O' i l ∈ R.commutant L) ∧ R.Free L Y') ∧
          ‖Y'-∑ j : Fin B.length, p•turnBy (auxHom Ω (Cfg d (n+1)) (R.sort X A (B.drop (B.length-j)))ᴴ)
            (turnBy (P.list (n+1) (B.drop (B.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ Y)‖ ≤ (2*ε+20*(n+1 : ℕ)*P.load (B++A)^(h+1))*‖Y‖ := by
  obtain ⟨A₀,hA₀,K⟩ := list_step W₁ W₂ W h C β hη hS hC hw
  refine ⟨A₀,hA₀,fun {Ω ι} _ _ _ {R γ} P {z X} hX {n B A} hD hA hB₀ FA FT hwB hl {c r ρ g N μ a u P₀ κ ε O E Y} Z hκ hκ' hfree hex hr hρ hc hT => ?_⟩
  intro p O'
  have hB : 0 < B.length := List.length_pos_iff.mpr hB₀
  have hBr : (0:ℝ) < B.length := by exact_mod_cast hB
  have hN : 0 ≤ N := (norm_nonneg _).trans (Z.entry 0 0)
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans (Z.size 0 0)
  obtain ⟨hBn,-,hBA⟩ := List.nodup_append.mp hD
  let lam := P.load (B++A)
  let q := 2*ε+20*(n+1 : ℕ)*lam^(h+1)
  have key (j : Fin B.length) : ∃ E' Y', CutForm 64 h η ξ S β (R.rotor z (B++A) hD) (P.short h n (B++A)) c r ρ (g+3*((h+2)*e)) (4*N) (4*μ) (4*a+(5120*R.weight z B+4*κ)*μ)
        (u+A₀^(ρ+g+(h+2)*e+1)*(a+(R.weight z B+κ)*μ)) (P₀+A₀*N) (R.next X z A (B.drop (B.length-j)) (hT j) O) E' Y' ∧
      (∀ L : List ι, (∀ i ∈ L, i ∉ B++A) → (∀ i l, R.next X z A (B.drop (B.length-j)) (hT j) O i l ∈ R.commutant L) ∧ R.Free L Y') ∧
      ‖Y'-turnBy (auxHom Ω (Cfg d (n+1)) (R.sort X A (B.drop (B.length-j)))ᴴ) (turnBy (P.list (n+1) (B.drop (B.length-j)) 0 (n+1) : Joint Ω d (n+1))ᴴ Y)‖ ≤ q*‖Y‖ := by
    let T := B.drop (B.length-j)
    let H := B.take (B.length-j)
    have hTB : T <:+ B := List.drop_suffix _ _
    have hHT : H++T = B := List.take_append_drop _ _
    have hwT : R.weight z T ≤ R.weight z B := by
      have e₁ : R.weight z B = R.weight z H+R.weight z T := by
        conv_lhs => rw [← hHT]
        rw [Registers.weight,List.map_append,List.sum_append]
        rfl
      linarith [R.weight_nonneg z H]
    have hlT : P.load T ≤ lam := by
      have e₁ : lam = P.load H+P.load T+P.load A := by
        simp only [lam]
        conv_lhs => rw [← hHT]
        rw [P.load_append,P.load_append]
      linarith [P.load_nonneg H,P.load_nonneg A]
    have hpow : P.load T^(h+1) ≤ lam^(h+1) := pow_le_pow_left₀ (P.load_nonneg T) hlT _
    have aux : ∀ (D : List ι) (hDD : D.Nodup), H++(T++A) = D → P.load D ≤ 1 → R.weight z D^h ≤ κ → ∃ E' Y',
        CutForm 64 h η ξ S β (R.rotor z D hDD) (P.short h n D) c r ρ (g+3*((h+2)*e)) (4*N) (4*μ) (4*a+(5120*R.weight z T+4*κ)*μ)
          (u+A₀^(ρ+g+(h+2)*e+1)*(a+(R.weight z T+κ)*μ)) (P₀+A₀*N) (R.next X z A T (hT j) O) E' Y' ∧
        (∀ L : List ι, (∀ i ∈ L, i ∉ D) → (∀ i l, R.next X z A T (hT j) O i l ∈ R.commutant L) ∧ R.Free L Y') ∧
        ‖Y'-turnBy (auxHom Ω (Cfg d (n+1)) (R.sort X A T)ᴴ) (turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ Y)‖ ≤
          (2*(ε+8*(n+1 : ℕ)*P.load D^(h+1))+4*(n+1 : ℕ)*P.load T^(h+1))*‖Y‖ := by
      rintro D hDD rfl hl' hκ''
      exact K P hX hDD hA (hT j) FA (FT T (hT j) hTB) (hwT.trans hwB) (hlT.trans hl) Z hκ hκ'' hfree (short_relation P h hDD hl' (by omega) (hex T hTB)) hr hρ hc
    obtain ⟨E',Y',h₁,h₂,h₃⟩ := aux (B++A) hD (by rw [← List.append_assoc,hHT]) hl hκ'
    refine ⟨E',Y',h₁.mono le_rfl le_rfl le_rfl ?_ ?_ le_rfl,h₂,h₃.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    · gcongr
    · gcongr
    · simp only [q]
      have : 4*((n+1 : ℕ):ℝ)*P.load T^(h+1) ≤ 4*((n+1 : ℕ):ℝ)*lam^(h+1) := by gcongr
      change 2*(ε+8*((n+1 : ℕ):ℝ)*lam^(h+1))+_ ≤ _
      linarith
  choose E' Y' h₁ h₂ h₃ using key
  have hp : ∀ _ : Fin B.length, (0:ℝ) ≤ (B.length:ℝ)⁻¹ := fun _ => by positivity
  have hp' : ∑ _ : Fin B.length, (B.length:ℝ)⁻¹ = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hBr.ne']
  refine ⟨∑ j, p•E' j,∑ j, p•Y' j,CutForm.average (R.weight_nonneg z (B++A)) hp hp' h₁,fun L hL => ⟨fun i l x hx F => ?_,?_⟩,?_⟩
  · exact Commute.sum_right _ _ _ fun j _ => ((h₂ j L hL).1 i l x hx F).smul_right p
  · exact Registers.Free.sum _ fun j _ => ((h₂ j L hL).2).smul p
  · rw [← sum_sub_distrib]
    have hpn : ‖p‖ = (B.length:ℝ)⁻¹ := by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    refine (norm_sum_le_of_le _ fun j _ => (?_ : _ ≤ (B.length:ℝ)⁻¹*(q*‖Y‖))).trans_eq ?_
    · rw [← smul_sub,norm_smul,hpn]
      exact mul_le_mul_of_nonneg_left (h₃ j) (by positivity)
    · rw [← sum_mul,hp',one_mul]

end Step
end Kpz.ThermalCorrected
