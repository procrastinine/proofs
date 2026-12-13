module

public import Mbl.Heisenberg.Rotation.Split
public import Mbl.Heisenberg.Rotation.Diagonalization

/-!
# Pulling the middle charge back to the original basis

In the rotated basis the interval Hamiltonian is almost diagonal.
The two contacts can be approximated by operators acting on the
corresponding half of the interval. The correction at the left end
uses conservation of total charge to exchange the roles of the halves.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Real Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {M : Finset Span} {Λ S : Finset ℤ}
  {K W : ℝ} {ω : Sample} {U A : Op b.volume}

lemma bracket_approx {X Y B : Op Λ} {ε l : ℝ}
    (hb : Commute B Y) (he : ‖X-B‖ ≤ ε) (hy : ‖Y‖ ≤ l) :
    ‖bracket X Y‖ ≤ 2*ε*l := by
  have he' : bracket (X-B) Y = bracket X Y := by rw [bracket_sub_left,bracket_vanish hb,sub_zero]
  rw [← he']
  exact (bracket_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    hy (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans he)))

def contactError (b : Grid) (K : ℝ) := 2*exp (-20*K*b.n)*b.length

lemma Localized.contact (hu : Localized b M K U) (hM : M ⊆ Span.all b)
    (hK : 1 ≤ K) (hn : 4*R+2 ≤ b.n) (h : b.volume ⊆ Λ) (e : Bool)
    (ha : Supported S (coords U A)) (hl : ‖coords U A‖ ≤ b.length)
    (hd : Disjoint (b.band e (b.n/2)) S) :
    ‖bracket (exchange Λ (b.boundary e)) (embed h A)‖ ≤ contactError b K := by
  obtain ⟨B,hb,he⟩ := (hu.tail Λ h e).middle hM hK hn
  have hv := Collar.unitary_embed h hu.unitary
  rw [←coords_norm hv,bracket_coords hv,Collar.coords_embed]
  exact bracket_approx (hb.commute (ha.embed h) hd) he ((norm_embed_le _ _).trans hl)

lemma Localized.interior (hu : Localized b M K U) (hW : 0 < W) (hK : 1 ≤ K)
    (h : b.volume ⊆ Λ) {E : Config b.volume → ℝ}
    (he : ‖coords U ((W⁻¹ : ℝ) • H b.volume W ω) - realDiag E‖ ≤ exp (-100*K*b.n))
    (ha : coords U A = b.halfCharge) :
    ‖embed h (bracket (H b.volume W ω) A)‖ ≤ W*contactError b K := by
  have hl : exp (-100*K*b.n) ≤ exp (-20*K*b.n) := by
    rw [exp_le_exp]
    linarith [mul_nonneg (show 0 ≤ K by linarith) (Nat.cast_nonneg (α := ℝ) b.n)]
  have hc : Commute (realDiag E) b.halfCharge := diag_commute _ _
  have hb := bracket_approx hc (he.trans hl) b.half_norm
  rw [←ha,←bracket_coords hu.unitary,coords_norm hu.unitary] at hb
  have heq : bracket ((W⁻¹ : ℝ) • H b.volume W ω) A = (W⁻¹ : ℝ) • bracket (H b.volume W ω) A := by
    simp only [bracket,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hW)] at hb
  exact (norm_embed_le h _).trans ((inv_mul_le_iff₀ hW).mp hb)

def corrected (b : Grid) (U : Op b.volume) := coords (star U) b.halfCharge

lemma Localized.corrected_eq (hu : Localized b M K U) : coords U (corrected b U) = b.halfCharge := by
  simpa only [star_star,corrected] using coords_inv (Unitary.star_mem hu.unitary) b.halfCharge

lemma Localized.left_contact (hu : Localized b M K U) (hM : M ⊆ Span.all b)
    (hK : 1 ≤ K) (hn : 4*R+2 ≤ b.n) (h : b.volume ⊆ Λ) :
    ‖bracket (exchange Λ b.x) (embed h (corrected b U - b.total))‖ ≤ contactError b K := by
  have hp : coords U (corrected b U - b.total) = b.halfCharge-b.total := by
    rw [coords_sub,hu.corrected_eq,coords_fixed hu.unitary hu.charge]
  refine hu.contact hM hK hn h false (S := Ioc b.middle b.right) ?_ ?_ ?_
  · rw [hp]
    exact b.other_supported
  · rw [hp]
    exact b.other_norm
  refine disjoint_left.mpr fun z hz hz' => ?_
  exact (mem_Ioc.mp hz').1.not_ge (mem_Icc.mp hz).2

lemma Localized.right_contact (hu : Localized b M K U) (hM : M ⊆ Span.all b)
    (hK : 1 ≤ K) (hn : 4*R+2 ≤ b.n) (h : b.volume ⊆ Λ) :
    ‖bracket (exchange Λ b.right) (embed h (corrected b U))‖ ≤ contactError b K := by
  refine hu.contact hM hK hn h true (S := Ioc b.x b.middle) ?_ ?_ ?_
  · rw [hu.corrected_eq]
    exact b.half_supported
  · rw [hu.corrected_eq]
    exact b.half_norm
  refine disjoint_left.mpr fun z hz hz' => ?_
  have h₁ : b.right-b.B*((b.n:ℤ)/2)+1 ≤ z := (mem_Icc.mp hz).1
  have h₂ := (mem_Ioc.mp hz').2
  have := b.middle_right
  omega

lemma residual_bound (hW : 0 < W) (hB : (b.B:ℝ) ≤ K) :
    W*contactError b K + contactError b K + contactError b K ≤ (W+1)*exp (-4*b.length) := by
  have hl : (b.length:ℝ) ≤ K*b.n := by
    rw [Grid.length,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
  have hx : 2*contactError b K ≤ exp (-4*b.length) := by
    have h₁ : 4*(b.length:ℝ) ≤ exp (4*b.length) := by linarith [add_one_le_exp (4*b.length)]
    calc
      _ = 4*(b.length:ℝ)*exp (-20*K*b.n) := by unfold contactError; ring
      _ ≤ exp (4*b.length)*exp (-20*K*b.n) := mul_le_mul_of_nonneg_right h₁ (exp_pos _).le
      _ ≤ _ := by
        rw [←exp_add,exp_le_exp]
        linarith [Nat.cast_nonneg (α := ℝ) b.length]
  have hn : 0 ≤ contactError b K := by unfold contactError; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (show 0 ≤ W+1 by positivity))
  nlinarith

theorem Diagonalized.insulating (hd : Diagonalized b W K ω) (hW : 0 < W)
    (hB : (b.B:ℝ) ≤ K) (hn : 4*R+2 ≤ b.n) (h : b.volume ⊆ Λ) :
    Insulating Λ W ω b.x b.length ((W+1)*exp (-4*b.length)) := by
  obtain ⟨M,U,E,hM,hu,he⟩ := hd
  have hK : 1 ≤ K := (show (1:ℝ) ≤ b.B by exact_mod_cast b.Bpos).trans hB
  refine ⟨embed h (corrected b U),?_,embed_supported _ _,?_,?_⟩
  · change star _ = _
    rw [←map_star,corrected,←coords_star,Grid.halfCharge,(left_selfAdjoint _ _).star_eq]
  · refine (norm_embed_le _ _).trans ?_
    rw [corrected,coords_norm (Unitary.star_mem hu.unitary)]
    exact b.half_norm
  change ‖bracket (H Λ W ω) (left Λ b.x + embed h (corrected b U))‖ ≤ _
  rw [b.current_split]
  have h₁ := hu.interior hW hK h he hu.corrected_eq
  have h₂ := hu.left_contact hM hK hn h
  have h₃ := hu.right_contact hM hK hn h
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans (residual_bound hW hB))

end Mbl.Heisenberg.Rotation

