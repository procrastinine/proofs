module

public import Squeezing.WaveQuantumNested

@[expose] public section

/-!
# Number and transverse spin terms after the occupation cutoff
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

variable {k : ℕ} {s : ℝ}

def wrap (R : ℝ) (k : ℕ) (A : Mode E) :=
  diag (cutoff R k)*A*diag (cutoff R k)

def root (s : ℝ) : Mode E := diag (fun j => Real.sqrt (1-j/(2*s)))

/-- The order of the square root and the letter fixes the shift in
the creation operator. On physical occupations these are the two
spin ladders divided by the square root of twice the spin. -/
def spin (s : ℝ) : Bool → Mode E
  | false => root s * down
  | true => up * root s

def number : Mode E := up*down

theorem number_apply (v : ℕ → E) (i : ℕ) : number v i = (i:ℂ) • v i := up_down v i

theorem root_minus (hs : 0 < s) (hR : 0 < R) :
    root s - (1 : Mode E) = ((R/s:ℝ):ℂ) • diag (defect s R) := by
  apply LinearMap.ext
  intro v
  funext i
  change root s v i - v i = ((R/s:ℝ):ℂ) • diag (defect s R) v i
  rw [root,diag_apply,diag_apply,smul_smul,←Complex.ofReal_mul,defect,←mul_assoc,
    show R/s*(s/R)=1 by field_simp,one_mul,Complex.ofReal_sub,Complex.ofReal_one,
    sub_smul,one_smul]

structure Local (R : ℝ) (k : ℕ) (c : ℝ) (A : Mode E) : Prop where
  support : Supported (edge R) A
  form : ∀ m ≤ k, Form R (rate R m) m 8 c A

theorem Local.positive (h : Local R k c A) : 0 ≤ c := (h.form 0 (Nat.zero_le _)).positive

theorem Local.grow (h : Local R k c A) (hc : c ≤ d) : Local R k d A :=
  ⟨h.support,fun m hm => (h.form m hm).grow le_rfl hc⟩

theorem Local.add (h : Local R k c A) (g : Local R k d B) : Local R k (c+d) (A+B) :=
  ⟨h.support.add g.support,fun m hm => (h.form m hm).add (g.form m hm)⟩

theorem Local.bound (h : Local R k c A) (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4)
    (bs : List Bool) (hb : bs.length ≤ k) (hl : edge R+k ≤ l) (v : ℕ → E) :
    mass l (nested (bs.map letter) A v) ≤ c*factor R bs.length^bs.length*mass l v :=
  h.support.nested_bound (h.form _ hb) hR ((by exact_mod_cast hb :
    (bs.length:ℝ) ≤ k).trans hk) le_rfl v (by omega)

theorem local_wrap (hR : 0 < R) (hn : n ≤ 6)
    (h : ∀ m ≤ k, Form R (rate R m) m n c A) :
    Local R k c (wrap R k A) := by
  refine ⟨cutoff_support _ _ _ (edge_gt _),?_⟩
  intro m hm
  have hf : Form R (rate R m) m 1 1 (diag (cutoff R k) : Mode E) :=
    .weight (smooth_cutoff hR hm)
  exact ((hf.mul (h _ hm)).mul hf).grow (by omega) (by simp)

theorem local_number (hR : 0 < R) (k : ℕ) :
    Local R k (4*R) (wrap R k (number : Mode E)) := by
  apply local_wrap hR (show 1+1 ≤ 6 by decide)
  intro m hm
  exact ((Form.basic true).mul (Form.basic false)).grow le_rfl
    (le_of_eq ((sq _).symm.trans (amplitude_sq hR)))

theorem local_letter (hR : 0 < R) (k : ℕ) (b : Bool) :
    Local R k (amplitude R) (wrap R k (letter b : Mode E)) :=
  local_wrap hR (show 1 ≤ 6 by decide) (fun _ _ => Form.basic b)

theorem form_delta (hR : 0 < R) (hm : (m:ℝ) ≤ R) (hs : 8*R ≤ s) (b : Bool) :
    Form R (rate R m) m 2 (4*(R/s)*amplitude R) (spin s b - letter b : Mode E) := by
  have ht : 0 < s := by linarith
  have hr : Form R (rate R m) m 1 (4*(R/s)) (root s - (1 : Mode E)) := by
    rw [root_minus ht hR]
    apply ((Form.weight (smooth_defect hR hm hs)).scale ((R/s:ℝ):ℂ)).grow le_rfl
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm]
  cases b
  · rw [spin,letter,show root s * down - down = (root s - (1 : Mode E)) * down by
      rw [sub_mul,one_mul]]
    exact hr.mul (.basic false)
  rw [spin,letter,show up * root s - up = up * (root s - (1 : Mode E)) by rw [mul_sub,mul_one]]
  exact ((Form.basic true).mul hr).grow le_rfl (mul_comm _ _).le

theorem local_correction (hR : 0 < R) (hk : (k:ℝ) ≤ R) (hs : 8*R ≤ s) (b : Bool) :
    Local R k (4*(R/s)*amplitude R) (wrap R k (spin s b - letter b : Mode E)) := by
  exact local_wrap hR (show 2 ≤ 6 by decide) (fun _ hm =>
    form_delta hR ((by exact_mod_cast hm : (_:ℝ) ≤ k).trans hk) hs _)

theorem local_spin (hR : 0 < R) (hk : (k:ℝ) ≤ R) (hs : 8*R ≤ s) (b : Bool) :
    Local R k (2*amplitude R) (wrap R k (spin s b : Mode E)) := by
  have hh := (local_correction (E:=E) hR hk hs b).add (local_letter hR k b)
  have he : wrap R k (spin s b - letter b : Mode E) + wrap R k (letter b) =
      wrap R k (spin s b) := by
    rw [wrap,wrap,wrap,mul_sub,sub_mul,sub_add_cancel]
  rw [he] at hh
  apply hh.grow
  rw [←add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (amplitude_nonneg _)
  have hf : R/s ≤ 1/4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

end Squeezing.WaveQuantum
