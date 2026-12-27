module

public import ExactResults.DriftTest

/-!
# Positive solutions of the negative Pell equation

The positive pairs for J² − 2Q² = −1 occur in order as odd powers of 1 + √2.
We use integer descent, including the smallest solution.
-/

@[expose] public section

namespace ExactResults.PellIndex

abbrev Surd := Zsqrtd (↑(2 : ℕ) : ℤ)

def root : Surd := ⟨1,1⟩
def invRoot : Surd := ⟨-1,1⟩

lemma root_unit : root * invRoot = 1 := by decide

lemma two_nonsquare : Zsqrtd.Nonsquare 2 := by
  constructor
  intro x he
  by_cases h : x ≤ 1
  · have h₀ := Nat.mul_le_mul h h
    omega
  · have h₀ := Nat.mul_le_mul (show 2 ≤ x by omega) (show 2 ≤ x by omega)
    omega

def term (d : ℕ) : Surd := root^(2*d+1)

lemma zero_term : term 0 = root := by simp [term]

lemma term_step (d : ℕ) : term (d+1) = term d * (⟨3,2⟩ : Surd) := by
  rw [term,term,show 2*(d+1)+1=2*d+1+2 by omega, pow_add,
    show root^2=(⟨3,2⟩ : Surd) by decide]

lemma step_re (d : ℕ) : (term (d+1)).re = 3*(term d).re + 4*(term d).im := by
  rw [term_step,Zsqrtd.re_mul]
  change (term d).re*3 + 2*(term d).im*2 = _
  ring

lemma step_im (d : ℕ) : (term (d+1)).im = 2*(term d).re + 3*(term d).im := by
  rw [term_step,Zsqrtd.im_mul]
  change (term d).re*2 + (term d).im*3 = _
  ring

lemma term_pos (d : ℕ) : 0 < (term d).re ∧ 0 < (term d).im := by
  induction d with
  | zero => decide
  | succ d ih => rw [step_re,step_im]; omega

lemma large_term {d : ℕ} (hd : 0 < d) : 7 ≤ (term d).re ∧ 5 ≤ (term d).im := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have := term_pos i
  rw [step_re,step_im]
  omega

lemma term_odd (d : ℕ) : (term d).re%2 = 1 ∧ (term d).im%2 = 1 := by
  induction d with
  | zero => decide
  | succ d ih => rw [step_re,step_im]; omega

theorem pell (d : ℕ) : (term d).re^2+1 = 2*(term d).im^2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [step_re,step_im]
    linear_combination ih

lemma index_unique : StrictMono fun d => (term d).re := by
  apply strictMono_nat_of_lt_succ
  intro d
  dsimp
  rw [step_re]
  have := term_pos d
  omega


lemma prev_pair {J Q : ℤ} (hJ : 1 < J) (hQ : 0 < Q) (he : J^2+1=2*Q^2) :
    0 < 3*J-4*Q ∧ 0 < 3*Q-2*J ∧ (3*J-4*Q)^2+1=2*(3*Q-2*J)^2 ∧
      3*J-4*Q < J := by
  have h3 : 3 ≤ J := by
    by_contra! h
    have h2 : J = 2 := by omega
    rw [h2] at he
    omega
  have hcmp : ∀ x y : ℤ, 0 ≤ y → y^2 < x^2 → 0 ≤ x → y < x := by
    intro x y hy hh hx
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hy hx)]
  have hj : 9 ≤ J^2 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · exact sub_pos.mpr (hcmp _ _ (by omega) (by nlinarith) (by omega))
  · exact sub_pos.mpr (hcmp _ _ (by omega) (by nlinarith) (by omega))
  · linear_combination he
  · have hu := hcmp (2*Q) J (by omega) (by nlinarith) (by omega)
    omega

theorem classify (J Q : ℤ) (hJ : 0 < J) (hQ : 0 < Q) (he : J^2+1=2*Q^2) :
    ∃ d : ℕ, term d = (⟨J,Q⟩ : Surd) := by
  by_cases hj : J=1
  · have hq : Q=1 := by nlinarith
    subst J Q
    exact ⟨0,zero_term⟩
  obtain ⟨hp,hq,he',hl⟩ := prev_pair (by omega : 1 < J) hQ he
  obtain ⟨d,hd⟩ := classify (3*J-4*Q) (3*Q-2*J) hp hq he'
  refine ⟨d+1,Zsqrtd.ext ?_ ?_⟩
  · rw [step_re,hd]
    dsimp
    ring
  · rw [step_im,hd]
    dsimp
    ring
termination_by J.toNat
decreasing_by omega

theorem unique_pell (J Q : ℤ) (hJ : 0 < J) (hQ : 0 < Q) (he : J^2+1=2*Q^2) :
    ∃! d : ℕ, term d = (⟨J,Q⟩ : Surd) := by
  obtain ⟨d,hd⟩ := classify _ _ hJ hQ he
  exact ⟨d,hd,fun y hy => index_unique.injective (congrArg Zsqrtd.re (hy.trans hd.symm))⟩

lemma norm_power (z : Surd) (i : ℕ) : (z^i).norm = z.norm^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,Zsqrtd.norm_mul,ih,pow_succ]

lemma root_norm (d : ℕ) : (root^(3*d+2)).norm = (-1:ℤ)^d := by
  rw [norm_power,show root.norm = -1 by decide,
    show 3*d+2 = d + 2*(d+1) by omega, pow_add,pow_mul]
  norm_num

end ExactResults.PellIndex
