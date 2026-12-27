module

public import ExactResults.BlockBound

/-!
# A resonant block and all its copies

A single nearby fraction forces a contribution at a suitable scale. Every
multiple giving the same fraction has the same weak sign, even when the
original fraction is unreduced. Only other fractions enter the error term.
-/

@[expose] public section

namespace ExactResults.ResonantBlock

open Real Finset RieszBump StrideEstimate DivisorBlocks BlockBound

noncomputable section

def signAt (α : ℝ) (r : ℚ) : ℝ := if (r:ℝ) ≤ α then 1 else -1

variable {N q m : ℕ} {t α : ℝ} {r : ℚ}

lemma sign_abs (α : ℝ) (r : ℚ) : |signAt α r|=1 := by
  unfold signAt
  split <;> simp

lemma sign_sin (α : ℝ) (q m : ℕ) :
    signAt α (nearest α q) * sin (2*π*offset α q*m) =
      sin (2*π*((q:ℝ)*gap α q)*m) := by
  rw [offset,gap,signAt]
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h),one_mul]
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),mul_neg,mul_neg,neg_one_mul,
      neg_mul,Real.sin_neg]

lemma sign_block (α : ℝ) (N q : ℕ) :
    signAt α (nearest α q) * block α N q =
      wave N q ((q:ℝ)*gap α q)/((N:ℝ)*q^2) := by
  rw [block,←mul_div_assoc,wave,mul_sum,wave]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [mul_left_comm,sign_sin]

lemma sin_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/4) :
    4*x ≤ sin (2*π*x) := by
  have he := Real.le_sin_mul (show 0 ≤ 4*x by positivity) (by linarith)
  rwa [show π/2*(4*x)=2*π*x by ring] at he

lemma term_nonneg (m : ℕ) (ht : 0 ≤ t) (hu : (N:ℝ)*t ≤ 1/4) :
    0 ≤ f N q m * sin (2*π*((q:ℝ)*t)*m) := by
  rcases le_total N (q*m) with h|h
  · rw [f_cut h,zero_mul]
  have hl : (q:ℝ)*m ≤ N := by exact_mod_cast h
  rw [show 2*π*((q:ℝ)*t)*m=2*π*((q:ℝ)*m*t) by ring]
  exact mul_nonneg (f_ge _ _ _) ((show 0 ≤ 4*((q:ℝ)*m*t) by positivity).trans
    (sin_bound (by positivity) ((mul_le_mul_of_nonneg_right hl ht).trans hu)))

lemma block_nonneg (h : nearest α q=r) (hu : (N:ℝ)*|α-(r:ℝ)| ≤ 1/4) :
    0 ≤ signAt α r * block α N q := by
  subst r
  rw [sign_block]
  exact div_nonneg (sum_nonneg fun m _ => term_nonneg m (abs_nonneg _) hu) (by positivity)

lemma middle_bound {x : ℝ} (hx : (N:ℝ)/4 ≤ x) (hu : x ≤ (N:ℝ)/2) :
    (N:ℝ)*√(N:ℝ)/8 ≤ bump N x := by
  have hs : √(N:ℝ)/2 ≤ √((N:ℝ)-x) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (by linarith)]
    linarith
  rw [bump,show (N:ℝ)*√(N:ℝ)/8=(N:ℝ)/4*(√(N:ℝ)/2) by ring]
  exact mul_le_mul hx hs (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) N])

lemma middle_term (ht : 0 ≤ t) (hl : 1/8 ≤ (N:ℝ)*t) (hu : (N:ℝ)*t ≤ 1/4)
    (h₁ : (N:ℝ)/4 ≤ (q:ℝ)*m) (h₂ : (q:ℝ)*m ≤ (N:ℝ)/2) :
    (N:ℝ)*√(N:ℝ)/64 ≤ f N q m * sin (2*π*((q:ℝ)*t)*m) := by
  have hw : (1:ℝ)/8 ≤ sin (2*π*((q:ℝ)*t)*m) := by
    rw [show 2*π*((q:ℝ)*t)*m=2*π*((q:ℝ)*m*t) by ring]
    apply le_trans _ (sin_bound (by positivity) _)
    · linarith [mul_le_mul_of_nonneg_right h₁ ht]
    · linarith [mul_le_mul_of_nonneg_right h₂ ht]
  rw [show (N:ℝ)*√(N:ℝ)/64=(N:ℝ)*√(N:ℝ)/8*(1/8) by ring]
  exact mul_le_mul (middle_bound h₁ h₂) hw (by norm_num) (f_ge _ _ _)

lemma middle_indices (hq : 0 < q) (hm : m ∈ Icc (N/(4*q)+1) (2*(N/(4*q)))) :
    m ∈ range (N+1) ∧ (N:ℝ)/4 ≤ (q:ℝ)*m ∧ (q:ℝ)*m ≤ (N:ℝ)/2 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have h₁ := (Nat.lt_mul_div_succ N (by omega : 0 < 4*q)).trans_le (Nat.mul_le_mul_left _ hl)
  have h₂ : 2*(q*m) ≤ N := by
    have he := Nat.mul_le_mul_left (2*q) hu
    nlinarith [Nat.mul_div_le N (4*q)]
  have ha : (N:ℝ) < 4*q*m := by exact_mod_cast h₁
  have hb : 2*((q:ℝ)*m) ≤ N := by exact_mod_cast h₂
  refine ⟨mem_range.mpr ?_,by linarith,by linarith⟩
  have hc : m ≤ q*m := Nat.le_mul_of_pos_left _ hq
  omega

lemma middle_count (hq : 0 < q) (hn : 8*q ≤ N) :
    (N:ℝ)/(8*q) ≤ ((N/(4*q):ℕ):ℝ) := by
  have he := Nat.lt_mul_div_succ N (by omega : 0 < 4*q)
  have ha : N ≤ 8*q*(N/(4*q)) := by nlinarith
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast ha

lemma wave_lower (hq : 0 < q) (hn : 8*q ≤ N) (ht : 0 ≤ t)
    (hl : 1/8 ≤ (N:ℝ)*t) (hu : (N:ℝ)*t ≤ 1/4) :
    (N:ℝ)/(8*q)*((N:ℝ)*√(N:ℝ)/64) ≤ wave N q ((q:ℝ)*t) := by
  let s := Icc (N/(4*q)+1) (2*(N/(4*q)))
  have hc : s.card=N/(4*q) := by unfold s; rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _m ∈ s, (N:ℝ)*√(N:ℝ)/64 := by
      rw [sum_const,nsmul_eq_mul,hc]
      exact mul_le_mul_of_nonneg_right (middle_count hq hn) (by positivity)
    _ ≤ ∑ m ∈ s, f N q m * sin (2*π*((q:ℝ)*t)*m) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨_,h₁,h₂⟩ := middle_indices hq hm
      exact middle_term ht hl hu h₁ h₂
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (middle_indices hq h).1)
      (fun m _ _ => term_nonneg m ht hu)

theorem block_lower (hq : 0 < q) (hn : 8*q ≤ N)
    (hl : 1/8 ≤ (N:ℝ)*gap α q) (hu : (N:ℝ)*gap α q ≤ 1/4) :
    gain (N:ℝ)/(512*(q:ℝ)^3) ≤ signAt α (nearest α q) * block α N q := by
  have hp : 0 < N := by omega
  rw [sign_block,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (wave_lower hq hn (abs_nonneg _) hl hu)
  rw [gain]
  apply le_of_eq
  field_simp
  norm_num

def others (α : ℝ) (N : ℕ) (r : ℚ) :=
  (Icc 1 N).filter fun d => nearest α d ≠ r

theorem main_and_error (hq : 0 < q) (hn : 8*q ≤ N)
    (hl : 1/8 ≤ (N:ℝ)*gap α q) (hu : (N:ℝ)*gap α q ≤ 1/4) :
    gain (N:ℝ)/(512*(q:ℝ)^3) ≤ |S α N| +
      ∑ d ∈ others α N (nearest α q), |block α N d| := by
  let r := nearest α q
  let u := signAt α r
  let s := (Icc 1 N).filter fun d => nearest α d = r
  have hs : q ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,by omega⟩,rfl⟩
  have hg : ∀ d ∈ s, 0 ≤ u*block α N d := fun d hd =>
    block_nonneg (mem_filter.mp hd).2 hu
  have he : ∑ d ∈ s, u*block α N d + ∑ d ∈ others α N r, u*block α N d = u*S α N := by
    rw [expansion α (by omega),mul_sum]
    exact sum_filter_add_sum_filter_not (Icc 1 N) (fun d => nearest α d = r)
      (fun d => u*block α N d)
  have hf : u*S α N ≤ |S α N| := by
    apply (le_abs_self _).trans_eq
    rw [abs_mul,show |u|=1 from sign_abs _ _,one_mul]
  have hh : -∑ d ∈ others α N r, |block α N d| ≤ ∑ d ∈ others α N r, u*block α N d := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro d _
    have h := neg_abs_le (u*block α N d)
    rwa [abs_mul,show |u|=1 from sign_abs _ _,one_mul] at h
  apply (block_lower hq hn hl hu).trans
  apply (single_le_sum hg hs).trans
  change _ ≤ _ + ∑ d ∈ others α N r, |block α N d|
  linarith

end

end ExactResults.ResonantBlock
