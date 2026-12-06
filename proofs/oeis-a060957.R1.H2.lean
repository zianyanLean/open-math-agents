import OMAReductions.R_oeis_a060957_R1

-- Triples give the coefficients at the first three indices.
namespace A060957Deletion

private abbrev Pt := ℕ × ℕ × ℕ
private abbrev Vec := ℕ →₀ ℕ

private noncomputable def emb (p : Pt) : Vec :=
  Finsupp.single 0 p.1 + Finsupp.single 1 p.2.1 + Finsupp.single 2 p.2.2

private def coords (v : Vec) : Pt := (v 0, v 1, v 2)

@[simp] private theorem coords_emb (p : Pt) : coords (emb p) = p := by
  simp [coords, emb]

private theorem emb_inj : Function.Injective emb := by
  intro p q h
  simpa using congrArg coords h

private theorem emb_add (p q : Pt) : emb (p + q) = emb p + emb q := by
  ext k
  rcases k with _ | (_ | (_ | k)) <;> simp [emb]

private theorem emb_sub (p q : Pt) : emb (p - q) = emb p - emb q := by
  ext k
  rcases k with _ | (_ | (_ | k)) <;> simp [emb, Finsupp.tsub_apply]

@[simp] private theorem emb_zero : emb 0 = 0 := by simp [emb]

private theorem emb_le (p q : Pt) (h : p ≤ q) : emb p ≤ emb q := by
  intro k
  rcases k with _ | (_ | (_ | k)) <;> simp [emb, h.1, h.2.1, h.2.2]

private theorem of_le_emb {u : Vec} {q : Pt} (h : u ≤ emb q) : emb (coords u) = u := by
  ext k
  rcases k with _ | (_ | (_ | k))
  · simp [coords, emb]
  · simp [coords, emb]
  · simp [coords, emb]
  · have hk := h (k+3)
    simpa [coords, emb, Finsupp.single_apply, eq_comm] using hk

private def v : Pt := (2, 1, 1)

-- The maximal triples of the ideal are (0,3,2), (2,1,1), and (4,0,1).
-- List the nonzero triples below them, with v kept separately for deletion.
private def deleted : List Pt := [
  (0,0,1), (0,0,2), (0,1,0), (0,1,1), (0,1,2),
  (0,2,0), (0,2,1), (0,2,2), (0,3,0), (0,3,1), (0,3,2),
  (1,0,0), (1,0,1), (1,1,0), (1,1,1),
  (2,0,0), (2,0,1), (2,1,0), (3,0,0), (3,0,1), (4,0,0), (4,0,1)]

private def generators := v :: deleted

private noncomputable def ideal (l : List Pt) : Finset Vec := l.toFinset.image emb

private theorem mem_ideal {x : Vec} {l : List Pt} :
    x ∈ ideal l ↔ ∃ p ∈ l, emb p = x := by simp [ideal]

private theorem ideal_cons (p : Pt) (l : List Pt) :
    ideal (p :: l) = insert (emb p) (ideal l) := by simp [ideal]

private theorem nodup_g : generators.Nodup := by decide

private theorem down_closed :
    (0 : Vec) ∉ ideal generators ∧
    ∀ u q : Vec, q ∈ ideal generators → u ≤ q → u ≠ 0 → u ∈ ideal generators := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_ideal.mp h
    have h0 : p = 0 := emb_inj (he.trans emb_zero.symm)
    exact (by decide : (0 : Pt) ∉ generators) (h0 ▸ hp)
  · rintro u _ hq hu hn
    obtain ⟨q, hmem, rfl⟩ := mem_ideal.mp hq
    have he := of_le_emb hu
    have hh : coords u ≤ q := by
      have h0 := hu 0
      have h1 := hu 1
      have h2 := hu 2
      exact ⟨by simpa [coords, emb] using h0,
        by simpa [coords, emb] using h1,
        by simpa [coords, emb] using h2⟩
    have hm : ∀ q ∈ generators, q ≤ ((4,3,2) : Pt) := by decide
    have hmax := hh.trans (hm q hmem)
    have hn' : coords u ≠ 0 := fun hz => hn (he.symm.trans ((congrArg emb hz).trans emb_zero))
    have tab : ∀ q ∈ generators, ∀ i : Fin 5, ∀ j : Fin 4, ∀ k : Fin 3,
        ((i.val,j.val,k.val) : Pt) ≤ q → ((i.val,j.val,k.val) : Pt) ≠ 0 →
          ((i.val,j.val,k.val) : Pt) ∈ generators := by decide
    refine mem_ideal.mpr ⟨coords u, ?_, he⟩
    exact tab q hmem ⟨_, Nat.lt_succ_of_le hmax.1⟩ ⟨_, Nat.lt_succ_of_le hmax.2.1⟩
      ⟨_, Nat.lt_succ_of_le hmax.2.2⟩ hh hn'

private def Rep (l : List Pt) (x : Vec) : Prop :=
  ∃ S ⊆ ideal l, ∑ u ∈ S, u = x

private def attainable : List Pt → Pt → Prop
  | [], p => p = 0
  | t :: l, p => attainable l p ∨ ∃ q, attainable l q ∧ t + q = p

private theorem rep_iff {l : List Pt} (hd : l.Nodup) (x : Vec) :
    Rep l x ↔ ∃ p, attainable l p ∧ emb p = x := by
  induction l generalizing x with
  | nil => simp [Rep, ideal, attainable, eq_comm]
  | cons t l ih =>
    obtain ⟨ht, hd⟩ := List.nodup_cons.mp hd
    have ht' : emb t ∉ ideal l := by
      intro h
      obtain ⟨q,hq,he⟩ := mem_ideal.mp h
      exact ht (emb_inj he ▸ hq)
    unfold Rep
    rw [ideal_cons, OMA.R_oeis_a060957_R1.subset_sum_insert_iff _ _ _ ht']
    constructor
    · rintro (h | ⟨S,hS,rfl⟩)
      · obtain ⟨p,hp,rfl⟩ := (ih hd x).mp h
        exact ⟨p, Or.inl hp, rfl⟩
      · obtain ⟨q,hq,he⟩ := (ih hd _).mp ⟨S,hS,rfl⟩
        exact ⟨t+q, Or.inr ⟨q,hq,rfl⟩, by rw [emb_add, he]⟩
    · rintro ⟨p, hp, rfl⟩
      rcases hp with hp | ⟨q,hq,rfl⟩
      · exact Or.inl ((ih hd _).mpr ⟨_,hp,rfl⟩)
      · obtain ⟨S,hS,he⟩ := (ih hd _).mpr ⟨_,hq,rfl⟩
        exact Or.inr ⟨S,hS,by rw [he, emb_add]⟩

private theorem bound {l : List Pt} {p : Pt} (h : attainable l p) : p ≤ l.sum := by
  induction l generalizing p with
  | nil => simpa [attainable] using h.le
  | cons t l ih =>
    rw [List.sum_cons]
    rcases h with h | ⟨q,hq,rfl⟩
    · exact (ih h).trans (le_add_self)
    · exact add_le_add le_rfl (ih hq)

-- Pack coordinates in base 64. All subset sums fit in three digits.
private def code (p : Pt) : ℕ := p.1 + 64 * p.2.1 + 4096 * p.2.2

private theorem code_add (p q : Pt) : code (p+q) = code p + code q := by
  simp [code]
  omega

private def bits : List Pt → ℕ
  | [] => 1
  | t :: l =>
    let b := bits l
    b ||| (b <<< code t)

private theorem bit_iff (l : List Pt) (n : ℕ) :
    (bits l).testBit n = true ↔ ∃ p, attainable l p ∧ code p = n := by
  induction l generalizing n with
  | nil =>
    change (1 : ℕ).testBit n = true ↔ ∃ p : Pt, p = 0 ∧ code p = n
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp [code, eq_comm]
  | cons t l ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨hge,h⟩)
      · obtain ⟨p,hp,he⟩ := (ih _).mp h
        exact ⟨p, Or.inl hp, he⟩
      · obtain ⟨q,hq,he⟩ := (ih _).mp h
        exact ⟨t+q, Or.inr ⟨q,hq,rfl⟩, by rw [code_add,he]; omega⟩
    · rintro ⟨p,hp,rfl⟩
      rcases hp with hp | ⟨q,hq,rfl⟩
      · exact Or.inl ((ih _).mpr ⟨p,hp,rfl⟩)
      · rw [code_add]
        exact Or.inr ⟨by omega, (ih _).mpr ⟨q,hq,by omega⟩⟩

private theorem code_inj {p q : Pt} (hp : p.1 < 64 ∧ p.2.1 < 64)
    (hq : q.1 < 64 ∧ q.2.1 < 64) (he : code p = code q) : p = q := by
  unfold code at he
  have hdiv : p.2.1 + 64*p.2.2 = q.2.1 + 64*q.2.2 := by omega
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private theorem rep_bit {l : List Pt} (hd : l.Nodup)
    (hb : l.sum.1 < 64 ∧ l.sum.2.1 < 64)
    (p : Pt) (hp : p.1 < 64 ∧ p.2.1 < 64) :
    Rep l (emb p) ↔ (bits l).testBit (code p) = true := by
  rw [rep_iff hd, bit_iff]
  constructor
  · rintro ⟨q,hq,he⟩
    exact ⟨q,hq, congrArg code (emb_inj he)⟩
  · rintro ⟨q,hq,he⟩
    have b := bound hq
    exact ⟨q,hq,congrArg emb (code_inj ⟨b.1.trans_lt hb.1,b.2.1.trans_lt hb.2⟩ hp he)⟩

-- The bit at code p in full records membership of p among the subset sums.
private def full := bits generators

-- Dilate a bit mask by the displacements 0,w,...,(2^n-1)w.
private def spread : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | n+1, w, m =>
    let b := spread n w m
    b ||| (b <<< (2^n*w))

private theorem shifted {m i : ℕ} (w : ℕ) (h : m.testBit i = true) :
    (m <<< w).testBit (i+w) = true := by simp [h]

private theorem spread_bit {m i : ℕ} (n w d : ℕ) (hd : d < 2^n) (h : m.testBit i = true) :
    (spread n w m).testBit (i+d*w) = true := by
  induction n generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [spread, this, h]
  | succ n ih =>
    simp only [spread, Nat.testBit_or, Bool.or_eq_true]
    by_cases hl : d < 2^n
    · exact Or.inl (ih d hl)
    · right
      rw [pow_succ] at hd
      have hlt : d - 2^n < 2^n := by omega
      have hsum : d - 2^n + 2^n = d := by omega
      have hi := shifted (2^n*w) (ih _ hlt)
      rwa [Nat.add_assoc, ← Nat.add_mul, hsum] at hi

-- Positive directions use a 32-unit offset so all mask shifts are left shifts.
private def offset : Ordering → ℕ → ℕ
  | .lt, w => 32*w
  | _, _ => 0

private def cone : Ordering → ℕ → ℕ → ℕ
  | .eq, _, m => m
  | .lt, w, m => spread 5 w m
  | .gt, w, m => (spread 5 w m) <<< w

private theorem cone_bit (j m w a b : ℕ) (ha : a < 32) (hb : b < 32)
    (h : m.testBit (j + b*w) = true) :
    (cone (compare a b) w m).testBit (j + a*w + offset (compare a b) w) = true := by
  rcases lt_trichotomy a b with hl | rfl | hg
  · rw [Nat.compare_eq_lt.mpr hl]
    have hd : a + 32 - b < 2^5 := by omega
    have hs : b + (a+32-b) = a+32 := by omega
    have hh := spread_bit 5 w _ hd h
    rwa [Nat.add_assoc, ← Nat.add_mul, hs, Nat.add_mul, ← Nat.add_assoc] at hh
  · simpa [cone, offset] using h
  · rw [Nat.compare_eq_gt.mpr hg]
    have hd : a - b - 1 < 2^5 := by omega
    have hs : b + (a-b-1) + 1 = a := by omega
    have hh := shifted w (spread_bit 5 w _ hd h)
    have he : j + b*w + (a-b-1)*w + w = j + a*w := by
      calc
        _ = j + (b + (a-b-1) + 1)*w := by simp only [Nat.add_mul, Nat.one_mul]; omega
        _ = _ := by rw [hs]
    rw [he] at hh
    simpa [cone, offset] using hh

private def base (s t u : Ordering) := offset s 1 + offset t 64 + offset u 4096

private def targets (s t u : Ordering) := cone u 4096 (cone t 64 (cone s 1 full))

private theorem target_bit (p q : Pt) (hp : p ≤ ((31,31,31) : Pt)) (hq : q ≤ ((31,31,31) : Pt))
    (hy : full.testBit (code q) = true) :
    let s := compare p.1 q.1
    let t := compare p.2.1 q.2.1
    let u := compare p.2.2 q.2.2
    (targets s t u).testBit (code p + base s t u) = true := by
  intro s t u
  have h1 := cone_bit (64*q.2.1 + 4096*q.2.2) full 1 p.1 q.1
    (Nat.lt_succ_of_le hp.1) (Nat.lt_succ_of_le hq.1)
    (by convert hy using 2; simp [code]; omega)
  have h2 := cone_bit (p.1 + offset s 1 + 4096*q.2.2) (cone s 1 full) 64 p.2.1 q.2.1
    (Nat.lt_succ_of_le hp.2.1) (Nat.lt_succ_of_le hq.2.1)
    (by convert h1 using 2; dsimp [s]; omega)
  have h3 := cone_bit (p.1 + offset s 1 + 64*p.2.1 + offset t 64)
    (cone t 64 (cone s 1 full)) 4096 p.2.2 q.2.2
    (Nat.lt_succ_of_le hp.2.2) (Nat.lt_succ_of_le hq.2.2)
    (by convert h2 using 2; dsimp [t]; omega)
  convert h3 using 2
  · rfl
  · dsimp [base, code, u]; omega

private def near : Ordering → ℕ → ℕ → ℕ
  | .eq, _, _ => 0
  | .lt, w, b => full <<< (b-w)
  | .gt, w, b => full <<< (b+w)

private def neighbors (s t u : Ordering) :=
  let b := base s t u
  near s 1 b ||| near t 64 b ||| near u 4096 b

-- For each of the 26 directions, check inclusion in the union of the
-- one-step masks. Each equality handles all pairs with that direction.
private def covered (s t u : Ordering) : Prop :=
  (((full <<< base s t u) &&& targets s t u) ||| neighbors s t u) = neighbors s t u

private theorem coverage (s t u : Ordering) (h : ¬ (s = .eq ∧ t = .eq ∧ u = .eq)) :
    covered s t u := by
  cases s <;> cases t <;> cases u <;> first | exact (h ⟨rfl,rfl,rfl⟩).elim | rfl

private def axisStep (w a b n : ℕ) : Prop :=
  (a < b ∧ full.testBit (n+w) = true) ∨ (b < a ∧ full.testBit (n-w) = true)

private theorem near_bit (w a b n c : ℕ) (hc : offset (compare a b) w ≤ c)
    (hn : (near (compare a b) w c).testBit (n+c) = true) : axisStep w a b n := by
  rcases lt_trichotomy a b with hl | rfl | hg
  · rw [Nat.compare_eq_lt.mpr hl] at hc hn
    change 32*w ≤ c at hc
    simp only [near, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
    refine Or.inl ⟨hl, ?_⟩
    simpa only [show n+c-(c-w) = n+w by omega] using hn.2
  · simp [near] at hn
  · rw [Nat.compare_eq_gt.mpr hg] at hn
    simp only [near, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact Or.inr ⟨hg, by simpa [Nat.add_comm c w, Nat.add_sub_add_right] using hn.2⟩

private theorem grid_step (p q : Pt) (hp : p ≤ ((31,31,31) : Pt)) (hq : q ≤ ((31,31,31) : Pt))
    (hx : full.testBit (code p) = true) (hy : full.testBit (code q) = true) (hne : p ≠ q) :
    axisStep 1 p.1 q.1 (code p) ∨ axisStep 64 p.2.1 q.2.1 (code p) ∨
      axisStep 4096 p.2.2 q.2.2 (code p) := by
  let s := compare p.1 q.1
  let t := compare p.2.1 q.2.1
  let u := compare p.2.2 q.2.2
  let b := base s t u
  have hd : ¬ (s = .eq ∧ t = .eq ∧ u = .eq) := by
    rintro ⟨hs,ht,hu⟩
    exact hne (Prod.ext (Nat.compare_eq_eq.mp hs)
      (Prod.ext (Nat.compare_eq_eq.mp ht) (Nat.compare_eq_eq.mp hu)))
  have hc := congrArg (fun m : ℕ => m.testBit (code p+b)) (coverage s t u hd)
  change (((full <<< b) &&& targets s t u) ||| neighbors s t u).testBit (code p+b) =
      (neighbors s t u).testBit (code p+b) at hc
  rw [Nat.testBit_or, Nat.testBit_and, shifted b hx, target_bit p q hp hq hy] at hc
  have hn : (neighbors s t u).testBit (code p+b) = true := hc.symm
  simp only [neighbors, Nat.testBit_or, Bool.or_eq_true] at hn
  rcases hn with (hs | ht) | hu
  · exact Or.inl (near_bit _ _ _ _ b (by dsimp [b,base,s]; omega) hs)
  · exact Or.inr (Or.inl (near_bit _ _ _ _ b (by dsimp [b,base,t]; omega) ht))
  · exact Or.inr (Or.inr (near_bit _ _ _ _ b (by dsimp [b,base,u]; omega) hu))

private def canStep (x y : Vec) : Prop :=
  ∃ k : ℕ, (x k < y k ∧ Rep generators (x + Finsupp.single k 1)) ∨
           (y k < x k ∧ Rep generators (x - Finsupp.single k 1))

private theorem small_sum : generators.sum = ((26,22,18) : Pt) := by decide

private theorem full_rep (p : Pt) (hp : p.1 < 64 ∧ p.2.1 < 64) :
    Rep generators (emb p) ↔ full.testBit (code p) = true :=
  rep_bit nodup_g (by rw [small_sum]; decide) p hp

private theorem lift_axis (p q e : Pt) (k : ℕ) (he : emb e = Finsupp.single k 1)
    (hp : p ≤ ((31,31,31) : Pt)) (hu : e ≤ ((1,1,1) : Pt))
    (h : axisStep (code e) (emb p k) (emb q k) (code p)) : canStep (emb p) (emb q) := by
  have hp₀ : p.1 ≤ 31 := hp.1
  have hp₁ : p.2.1 ≤ 31 := hp.2.1
  have hu₀ : e.1 ≤ 1 := hu.1
  have hu₁ : e.2.1 ≤ 1 := hu.2.1
  rcases h with ⟨hl,hb⟩ | ⟨hg,hb⟩
  · refine ⟨k, Or.inl ⟨hl, ?_⟩⟩
    rw [← he, ← emb_add, full_rep _ (by constructor <;> change _ + _ < 64 <;> omega), code_add]
    exact hb
  · have hle : Finsupp.single k 1 ≤ emb p := by
      intro j
      by_cases hj : k = j
      · subst j; simp; omega
      · simp [hj]
    rw [← he] at hle
    have hep : e ≤ p := by
      have hh : coords (emb e) ≤ coords (emb p) := ⟨hle 0,hle 1,hle 2⟩
      simpa using hh
    have hc : code (p-e) + code e = code p := by rw [← code_add, tsub_add_cancel_of_le hep]
    refine ⟨k, Or.inr ⟨hg, ?_⟩⟩
    rw [← he, ← emb_sub, full_rep _ (by constructor <;> change _ - _ < 64 <;> omega)]
    rwa [show code p - code e = code (p-e) by omega] at hb

private theorem geodesic (x y : Vec) (hx : Rep generators x) (hy : Rep generators y) (hne : x ≠ y) :
    canStep x y := by
  obtain ⟨p,hp,rfl⟩ := (rep_iff nodup_g _).mp hx
  obtain ⟨q,hq,rfl⟩ := (rep_iff nodup_g _).mp hy
  have lim : generators.sum ≤ ((31,31,31) : Pt) := by rw [small_sum]; decide
  have bp := (bound hp).trans lim
  have bq := (bound hq).trans lim
  have gp := (bit_iff _ _).mpr ⟨p,hp,rfl⟩
  have gq := (bit_iff _ _).mpr ⟨q,hq,rfl⟩
  rcases grid_step p q bp bq gp gq (fun h => hne (congrArg emb h)) with h | h | h
  · apply lift_axis p q (1,0,0) 0 (by simp [emb]) bp (by decide)
    simpa [code,emb] using h
  · apply lift_axis p q (0,1,0) 1 (by simp [emb]) bp (by decide)
    simpa [code,emb] using h
  · apply lift_axis p q (0,0,1) 2 (by simp [emb]) bp (by decide)
    simpa [code,emb] using h

private theorem erase_v : (ideal generators).erase (emb v) = ideal deleted := by
  have hv : emb v ∉ ideal deleted := by
    intro h
    obtain ⟨q,hq,he⟩ := mem_ideal.mp h
    exact (List.nodup_cons.mp nodup_g).1 (emb_inj he ▸ hq)
  rw [generators, ideal_cons, Finset.erase_insert hv]

private theorem deleted_rep (p : Pt) (hb : p.1 < 64 ∧ p.2.1 < 64) :
    Rep deleted (emb p) ↔ (bits deleted).testBit (code p) = true :=
  rep_bit (List.nodup_cons.mp nodup_g).2 (by decide) p hb

-- After deleting v the endpoints a and x remain attainable, while the
-- intermediate triples (16,15,4) and (15,15,4) are both absent.
private def a : Pt := (14,14,3)
private def x : Pt := (17,16,5)

private theorem counterexample : ¬ OMA.R_oeis_a060957_R1.H2 := by
  intro h
  have hv : emb v ∈ ideal generators := mem_ideal.mpr ⟨v,List.mem_cons_self,rfl⟩
  have hh := h (ideal generators) (emb v) down_closed hv geodesic (emb a) (emb x)
  rw [erase_v] at hh
  have ha : Rep deleted (emb a) := (deleted_rep _ (by decide)).mpr (by decide)
  have hx : Rep deleted (emb x) := (deleted_rep _ (by decide)).mpr (by decide)
  rw [← emb_add, ← emb_add, ← emb_sub] at hh
  rcases hh ha hx (emb_le _ _ (by decide)) (emb_le _ _ (by decide))
      (fun he => (by decide : x ≠ a+v+v) (emb_inj he)) with h₁ | h₂
  · have hb := (deleted_rep (a+v) (by decide)).mp h₁
    exact (by decide : (bits deleted).testBit (code (a+v)) ≠ true) hb
  · have hb := (deleted_rep (x-v) (by decide)).mp h₂
    exact (by decide : (bits deleted).testBit (code (x-v)) ≠ true) hb

end A060957Deletion

theorem OMA.disproof : ¬ (OMA.R_oeis_a060957_R1.H2) :=
  A060957Deletion.counterexample
