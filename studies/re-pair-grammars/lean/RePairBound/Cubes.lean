import RePairBound.Missed

/-! A periodic row has the same history up to a shift (section 4). -/

open Finset
set_option linter.all false
open scoped Classical
namespace RP
variable {α : Type*} {w : ℤ → α} {n : ℤ} {R G : ℕ} {H : Run w n R} {B : Hier w n G}
lemma wd_eq2 {w w1 : ℤ → α} {a b a' b' : ℤ} (h : a ≤ b) (h' : a' ≤ b') : wd w a b = wd w1 a' b' ↔ b - a = b' - a' ∧ ∀ i, 0 ≤ i → i < b-a → w (a+i) = w1 (a'+i) := by
  unfold wd
  constructor
  · intro e
    have e1 := congrArg List.length e
    rw [List.length_ofFn, List.length_ofFn] at e1
    have e2 : b - a = b' - a' := by omega
    refine ⟨e2, fun i h1 h2 => ?_⟩
    have := congrArg (fun l => l[i.toNat]?) e
    simp only [List.getElem?_ofFn] at this
    rw [dif_pos (by omega), dif_pos (by omega)] at this
    have := Option.some.inj this
    simpa [Int.toNat_of_nonneg h1] using this
  · rintro ⟨e, s⟩
    have : (b-a).toNat = (b'-a').toNat := by omega
    refine List.ext_getElem (by simp [this]) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn]
    rw [List.length_ofFn] at h1
    exact s i (by omega) (by omega)
lemma site_tr2 {w w1 : ℤ → α} {S S1 : Set ℤ} {x y : List α} {a a' l : ℤ} (raw : ∀ i, 0 ≤ i → i < l → w (a+i) = w1 (a'+i)) (ag : Ag S S1 a a' l) {d0 d e : ℤ} (h0 : 0 ≤ d0) (h1 : d0 < d) (h2 : d < e) (h3 : e ≤ l) (c0 : a+d0 ∈ S) (c1 : a+e ∈ S)
    (h : Site w S x y (a+d)) : Site w1 S1 x y (a'+d) := by
  obtain ⟨p, q, hp, hq, e1, e2⟩ := h
  have p1 := hp.2.2.2 _ c0; have p2 := hp.2.2.1
  have q1 := hq.2.2.2 _ c1; have q2 := hq.2.2.1
  have hp' := adj_tr ag (d1 := p-a) (d2 := d) (by omega) (by omega) (by rwa [show a+(p-a) = p by ring])
  have hq' := adj_tr ag (d1 := d) (d2 := q-a) (by omega) (by omega) (by rwa [show a+(q-a) = q by ring])
  refine ⟨_, _, hp', hq', ?_, ?_⟩
  · rw [← e1, eq_comm, wd_eq2 (by omega) (by omega)]
    refine ⟨by ring, fun i i1 i2 => ?_⟩
    have := raw (p-a+i) (by omega) (by omega); convert this using 2 <;> ring
  · rw [← e2, eq_comm, wd_eq2 (by omega) (by omega)]
    refine ⟨by ring, fun i i1 i2 => ?_⟩
    have := raw (d+i) (by omega) (by omega); convert this using 2 <;> ring
/-- periodic extension of the cuts and of the letters of a cube, placed at `k` -/
def Pt (H : Run w n R) (a p k : ℤ) (τ : ℕ) : Set ℤ := {i | a + (i-k) % p ∈ H.C τ}
def Wt (w : ℤ → α) (a p k : ℤ) (i : ℤ) : α := w (a + (i-k) % p)
lemma cube_raw {t : ℕ} {a p : ℤ} (hc : Cube H t a p) : ∀ i, 0 ≤ i → i < 3*p → w (a+i) = w (a + i%p) := by
  have := per_mod (L := 2*p) hc.1 hc.2.2.2.2; intro i h1 h2; exact this i h1 (by omega)
lemma cube_ag {t : ℕ} (ht : t ≤ R) {a p : ℤ} (hc : Cube H t a p) {τ : ℕ} (hτ : τ ≤ t) : ∀ x, 0 ≤ x → x ≤ 3*p → (a+x ∈ H.C τ ↔ a + x%p ∈ H.C τ) := by
  obtain ⟨p0, h1, h2, h3, h4⟩ := hc
  have ag := H.replay ht (a := a) (a' := a+p) (l := 2*p) (by omega) (fun i i1 i2 => by rw [h4 i i1 i2]; congr 1; ring) h1.1 h2.2.1 h1.2.1 (by rw [show a+p+2*p = a+3*p by ring]; exact h3.2.1) τ hτ
  have g : ∀ d, 0 ≤ d → d ≤ 2*p → (a+d ∈ H.C τ ↔ a+p+d ∈ H.C τ) := ag
  intro x x1 x2
  rcases lt_or_ge x p with c | c
  · rw [Int.emod_eq_of_lt x1 c]
  have e1 := g (x-p) (by omega) (by omega)
  rw [show a+p+(x-p) = a+x by ring] at e1
  rcases lt_or_ge x (2*p) with c' | c'
  · rw [← e1, show x % p = x - p by rw [← Int.sub_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)]
  have e2 := g (x-2*p) (by omega) (by omega)
  rw [show a+p+(x-2*p) = a+(x-p) by ring] at e2
  rcases lt_or_ge x (3*p) with c'' | c''
  · rw [← e1, ← e2, show x % p = x - 2*p by rw [← Int.sub_emod_right, ← Int.sub_emod_right]; rw [show x-p-p = x-2*p by ring]; exact Int.emod_eq_of_lt (by omega) (by omega)]
  · have e3 := g 0 le_rfl (by omega)
    obtain rfl : x = 3*p := by omega
    rw [← e1, ← e2, show 3*p-2*p = p by ring, show (3*p) % p = 0 from Int.mul_emod_left _ _, e3, add_zero]
lemma mod_shift (b k p d : ℤ) : (b - p - (b-k)%p + d - k) % p = d % p := by
  have := Int.emod_add_mul_ediv (b-k) p
  have e : b - p - (b-k)%p + d - k = d + p*((b-k)/p - 1) := by rw [mul_sub]; linarith
  rw [e, Int.add_mul_emod_self_left]
lemma pstep {t : ℕ} (ht : t ≤ R) {a p : ℤ} (hc : Cube H t a p) (k : ℤ) {τ : ℕ} (hτ : τ < t) : Step (Wt w a p k) (Pt H a p k τ) (Pt H a p k (τ+1)) (H.x τ) (H.y τ) := by
  have p0 := hc.1
  refine ⟨fun i hi => H.anti (Nat.le_succ τ) (by omega) hi, fun b hb => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, e = (b-k)%p := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ Int.emod_nonneg _ p0.ne'
  have e1 : e < p := he ▸ Int.emod_lt_of_pos _ p0
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 = b - p - e := ⟨_, rfl⟩
  have Agg : ∀ τ' ≤ t, Ag (H.C τ' : Set ℤ) (Pt H a p k τ') a b0 (3*p) := by
    intro τ' h d d1 d2
    have := cube_ag ht hc h d d1 d2
    show a+d ∈ H.C τ' ↔ a + (b0+d-k)%p ∈ H.C τ'
    rw [this, hb0, he, mod_shift]
  have raw : ∀ i, 0 ≤ i → i < 3*p → w (a+i) = Wt w a p k (b0+i) := by
    intro i i1 i2; unfold Wt; rw [cube_raw hc i i1 i2, hb0, he, mod_shift]
  have A0 := Agg τ (by omega); have A1 := Agg (τ+1) (by omega)
  have s := H.anti (show τ ≤ t by omega) ht
  have ca : a ∈ H.C τ := s hc.2.1.1
  have cb : a+3*p ∈ H.C τ := s hc.2.2.2.1.2.1
  have eb : b = b0 + (p+e) := by omega
  have ca' : b0 + 0 ∈ Pt H a p k τ := (A0 0 le_rfl (by omega)).1 (by rw [add_zero]; exact ca)
  have cb' : b0 + 3*p ∈ Pt H a p k τ := (A0 _ (by omega) le_rfl).1 cb
  have mb : a+(p+e) ∈ H.C τ := (A0 _ (by omega) (by omega)).2 (by rw [← eb]; exact hb)
  have key := (H.st τ (by omega)).2 _ (mem_coe.2 mb)
  have i1 := A1 (p+e) (by omega) (by omega)
  rw [eb, ← i1, key]
  constructor
  · rintro ⟨s1, s2⟩
    refine ⟨site_tr2 raw A0 le_rfl (by omega : 0 < p+e) (by omega) le_rfl (by rw [add_zero]; exact ca) cb s1, fun q hq => ?_⟩
    have q1 := hq.2.2.2 _ ca'; have q2 := hq.2.2.1
    have := adj_tr A0.symm (d1 := q-b0) (d2 := p+e) (by omega) (by omega) (by rwa [show b0+(q-b0) = q by ring])
    have := (A1 _ (by omega) (by omega)).1 (s2 _ this); rwa [show b0+(q-b0) = q by ring] at this
  · rintro ⟨s1, s2⟩
    refine ⟨site_tr2 (fun i i1 i2 => (raw i i1 i2).symm) A0.symm le_rfl (by omega : 0 < p+e) (by omega) le_rfl ca' cb' s1, fun q hq => ?_⟩
    have q1 := hq.2.2.2 _ (mem_coe.2 ca); have q2 := hq.2.2.1
    have := adj_tr A0 (d1 := q-a) (d2 := p+e) (by omega) (by omega) (by rwa [show a+(q-a) = q by ring])
    have := (A1 _ (by omega) (by omega)).2 (s2 _ this); rwa [show a+(q-a) = q by ring] at this
section lock
variable {W : ℤ → α} {S S' S1 S1' : Set ℤ} {x y : List α}
lemma site_shift {σ b c0 c1 : ℤ} (hW : ∀ i, W (i+σ) = W i) (hS : ∀ i, i ∈ S ↔ i+σ ∈ S1) (h0 : c0 ∈ S) (h1 : c0 < b) (h2 : c1 ∈ S) (h3 : b < c1) (h : Site W S x y b) : Site W S1 x y (b+σ) := by
  have := site_tr2 (w := W) (w1 := W) (S := S) (S1 := S1) (a := c0) (a' := c0+σ) (l := c1-c0) (fun i _ _ => by rw [show c0+σ+i = c0+i+σ by ring, hW]) (fun d _ _ => by rw [show c0+σ+d = c0+d+σ by ring]; exact hS _)
    (d0 := 0) (d := b-c0) (e := c1-c0) le_rfl (by omega) (by omega) le_rfl (by rwa [add_zero]) (by rwa [show c0+(c1-c0) = c1 by ring]) (by rwa [show c0+(b-c0) = b by ring])
  rwa [show c0+σ+(b-c0) = b+σ by ring] at this
lemma lock {σ : ℤ} (hW : ∀ i, W (i+σ) = W i) (hS : ∀ i, i ∈ S ↔ i+σ ∈ S1) (h : Step W S S' x y) (h1 : Step W S1 S1' x y) (left : ∀ N, ∃ c ≤ N, c ∈ S ∧ (c ∈ S' ↔ c+σ ∈ S1')) (right : ∀ N : ℤ, ∃ c ∈ S, N < c) :
    ∀ i, i ∈ S' ↔ i+σ ∈ S1' := by
  intro i
  obtain ⟨c, c1, c2, c3⟩ := left i
  obtain ⟨e, e1, e2⟩ := right i
  have := step_agree h h1 (a := c) (a' := c+σ) (l := e-c) (fun i _ _ => by rw [show c+σ+i = c+i+σ by ring, hW]) (fun d _ _ => by rw [show c+σ+d = c+d+σ by ring]; exact hS _)
    (e0 := 0) le_rfl (by omega) (by rwa [add_zero]) (by rwa [add_zero, add_zero]) (i-c) (by omega) (Or.inr ⟨e-c, by omega, le_rfl, by rwa [show c+(e-c) = e by ring]⟩)
  rwa [show c+(i-c) = i by ring, show c+σ+(i-c) = i+σ by ring] at this
lemma mul_far (p N : ℤ) (hp : 0 < p) (c : ℤ) : ∃ k : ℕ, c - k*p ≤ N ∧ N < c + k*p := by
  refine ⟨(c-N).natAbs+1, ?_, ?_⟩
  all_goals
    have : ((((c-N).natAbs+1 : ℕ)) : ℤ) ≤ (((c-N).natAbs+1 : ℕ) : ℤ)*p := le_mul_of_one_le_right (by positivity) hp
    omega
lemma per_mul {β : Type*} {f : ℤ → β} {p : ℤ} (h : ∀ i, f (i+p) = f i) (k : ℕ) : ∀ i, f (i+k*p) = f i := by
  induction k with
  | zero => intro i; simp
  | succ k ih => intro i; push_cast; rw [show i+((k:ℤ)+1)*p = i+k*p+p by ring, h, ih]
lemma per_neg {β : Type*} {f : ℤ → β} {p : ℤ} (h : ∀ i, f (i+p) = f i) (k : ℕ) : ∀ i, f (i-k*p) = f i := by
  intro i; have := per_mul h k (i-k*p); rwa [sub_add_cancel, eq_comm] at this
/-- the scan of a periodic row is the same up to a shift -/
lemma lockstep {p σ c0 : ℤ} (hp : 0 < p) (hWp : ∀ i, W (i+p) = W i) (hSp : ∀ i, i+p ∈ S ↔ i ∈ S) (c0S : c0 ∈ S)
    (hW : ∀ i, W (i+σ) = W i) (hS : ∀ i, i ∈ S ↔ i+σ ∈ S1) (h : Step W S S' x y) (h1 : Step W S1 S1' x y) :
    ∃ σ', (∀ i, W (i+σ') = W i) ∧ ∀ i, i ∈ S' ↔ i+σ' ∈ S1' := by
  have SP : ∀ (k : ℕ) i, i - k*p ∈ S ↔ i ∈ S := fun k i => iff_of_eq (per_neg (f := fun i => i ∈ S) (fun i => propext (hSp i)) k i)
  have SP' : ∀ (k : ℕ) i, i + k*p ∈ S ↔ i ∈ S := fun k i => iff_of_eq (per_mul (f := fun i => i ∈ S) (fun i => propext (hSp i)) k i)
  have right : ∀ N : ℤ, ∃ c ∈ S, N < c := fun N => by obtain ⟨k, _, h2⟩ := mul_far p N hp c0; exact ⟨_, (SP' k c0).2 c0S, h2⟩
  have left : ∀ N : ℤ, ∃ c ∈ S, c < N := fun N => by obtain ⟨k, h2, _⟩ := mul_far p (N-1) hp c0; exact ⟨_, (SP k c0).2 c0S, by omega⟩
  by_cases A : ∃ c ∈ S, ¬ Site W S x y c
  · obtain ⟨c, cS, hc⟩ := A
    refine ⟨σ, hW, lock hW hS h h1 (fun N => ?_) right⟩
    obtain ⟨k, k1, _⟩ := mul_far p N hp c
    refine ⟨c-k*p, k1, (SP k c).2 cS, iff_of_true ?_ ?_⟩
    · by_contra hn
      have s := ((h.2 _ ((SP k c).2 cS)).1 hn).1
      obtain ⟨l, l1, l2⟩ := left (c-k*p); obtain ⟨r, r1, r2⟩ := right (c-k*p)
      have := site_shift (S1 := S) (σ := k*p) (per_mul hWp k) (fun i => (SP' k i).symm) l1 l2 r1 r2 s
      rw [sub_add_cancel] at this; exact hc this
    · by_contra hn
      have m : c-k*p+σ ∈ S1 := (hS _).1 ((SP k c).2 cS)
      have s := ((h1.2 _ m).1 hn).1
      obtain ⟨l, l1, l2⟩ := left (c-k*p); obtain ⟨r, r1, r2⟩ := right (c-k*p)
      have := site_shift (S := S1) (S1 := S) (σ := k*p-σ) (fun i => by rw [show i+(k*p-σ) = i-σ+k*p by ring, per_mul hWp k, ← hW (i-σ), sub_add_cancel])
        (fun i => by rw [show i+(k*p-σ) = i-σ+k*p by ring, SP' k, hS, sub_add_cancel]) ((hS l).1 l1) (by omega) ((hS r).1 r1) (by omega) s
      rw [show c-k*p+σ+(k*p-σ) = c by ring] at this; exact hc this
  · push Not at A
    obtain ⟨a, c, h2, h3, h4, h5⟩ := A c0 c0S
    obtain ⟨a', c', h2', h3', h4', h5'⟩ := A c h3.2.1
    obtain rfl := h2'.left h3
    have xy : x = y := h4'.symm.trans h5
    subst xy
    obtain ⟨m, hm⟩ : ∃ m, m = c - a' := ⟨_, rfl⟩
    have m0 : 0 < m := by have := h3.2.2.1; omega
    have F : ∀ b ∈ S, Adj S (b-m) b ∧ Adj S b (b+m) ∧ ∀ i, 0 ≤ i → i < m → W (b-m+i) = W (b+i) := by
      intro b hb
      obtain ⟨z, z', i1, i2, i3, i4⟩ := A b hb
      have o1 := i1.2.2.1; have o2 := i2.2.2.1; have o3 := h3.2.2.1
      have l1 := ((wd_eq o1.le o3.le).1 (i3.trans h5.symm)).1; have l2 := ((wd_eq o2.le o3.le).1 (i4.trans h5.symm)).1
      have l3 := ((wd_eq o1.le o2.le).1 (i3.trans i4.symm)).2
      obtain rfl : z = b-m := by omega
      obtain rfl : z' = b+m := by omega
      exact ⟨i1, i2, fun i j1 j2 => l3 i j1 (by omega)⟩
    have Fp : ∀ i, i+m ∈ S ↔ i ∈ S := fun i => ⟨fun h => by have := (F _ h).1.1; rwa [add_sub_cancel_right] at this, fun h => (F _ h).2.1.2.1⟩
    have Wm : ∀ i, W (i+m) = W i := by
      intro i
      have : ∃ b ∈ S, b ≤ i ∧ i < b+m := by
        have e := Int.emod_add_mul_ediv (i-a') m
        have r1 := Int.emod_nonneg (i-a') m0.ne'; have r2 := Int.emod_lt_of_pos (i-a') m0
        refine ⟨a' + m*((i-a')/m), ?_, by omega, by omega⟩
        rcases Int.eq_nat_or_neg ((i-a')/m) with ⟨k, hk | hk⟩
        · rw [hk, mul_comm]; exact (iff_of_eq (per_mul (f := fun i => i ∈ S) (fun i => propext (Fp i)) k a')).2 c0S
        · rw [hk, show a' + m * -(k:ℤ) = a' - k*m by ring]; exact (iff_of_eq (per_neg (f := fun i => i ∈ S) (fun i => propext (Fp i)) k a')).2 c0S
      obtain ⟨b, b1, b2, b3⟩ := this
      have := (F _ (F b b1).2.1.2.1).2.2 (i-b) (by omega) (by omega)
      rw [show b+m-m+(i-b) = i by ring, show b+m+(i-b) = i+m by ring] at this; exact this.symm
    have alt : ∀ b ∈ S, (b ∉ S' ↔ b-m ∈ S') := by
      intro b hb
      rw [h.2 b hb]
      exact ⟨fun h => h.2 _ (F b hb).1, fun h => ⟨A b hb, fun a ha => by rw [ha.left (F b hb).1]; exact h⟩⟩
    have F1 : ∀ b ∈ S1, Adj S1 (b-m) b ∧ Site W S1 x x b := by
      intro b hb
      have hb' : b-σ ∈ S := (hS _).2 (by rwa [sub_add_cancel])
      have g := F _ hb'
      have := site_shift (S := S) (S1 := S1) (σ := σ) hW hS g.1.1 g.1.2.2.1 g.2.1.2.1 g.2.1.2.2.1 (A _ hb')
      rw [sub_add_cancel] at this
      refine ⟨⟨by have := (hS _).1 g.1.1; rwa [show b-σ-m+σ = b-m by ring] at this, hb, by omega, fun c hc => ?_⟩, this⟩
      have := g.1.2.2.2 (c-σ) ((hS _).2 (by rwa [sub_add_cancel])); omega
    have alt1 : ∀ b ∈ S1, (b ∉ S1' ↔ b-m ∈ S1') := by
      intro b hb
      rw [h1.2 b hb]
      exact ⟨fun h => h.2 _ (F1 b hb).1, fun h => ⟨(F1 b hb).2, fun a ha => by rw [ha.left (F1 b hb).1]; exact h⟩⟩
    have two : ∀ (k : ℕ) b, b ∈ S → b-(2*k:ℕ)*m ∈ S ∧ (b-(2*k:ℕ)*m ∈ S' ↔ b ∈ S') := by
      intro k; induction k with
      | zero => intro b hb; simpa using hb
      | succ k ih =>
        intro b hb
        have q := ih b hb
        have q1 := alt _ q.1; have q2 := (F _ q.1).1.1; have q3 := alt _ q2; have q4 := (F _ q2).1.1
        have e : b-(2*(k+1):ℕ)*m = b-(2*k:ℕ)*m-m-m := by push_cast; ring
        rw [e]; exact ⟨q4, by tauto⟩
    have two1 : ∀ (k : ℕ) b, b ∈ S1 → b-(2*k:ℕ)*m ∈ S1 ∧ (b-(2*k:ℕ)*m ∈ S1' ↔ b ∈ S1') := by
      intro k; induction k with
      | zero => intro b hb; simpa using hb
      | succ k ih =>
        intro b hb
        have q := ih b hb
        have q1 := alt1 _ q.1; have q2 := (F1 _ q.1).1.1; have q3 := alt1 _ q2; have q4 := (F1 _ q2).1.1
        have e : b-(2*(k+1):ℕ)*m = b-(2*k:ℕ)*m-m-m := by push_cast; ring
        rw [e]; exact ⟨q4, by tauto⟩
    have far : ∀ N : ℤ, ∃ k : ℕ, a'-(2*k:ℕ)*m ≤ N := fun N => by
      obtain ⟨k, k1, _⟩ := mul_far (2*m) N (by omega) a'; exact ⟨k, by push_cast; linarith⟩
    by_cases g : (a' ∈ S' ↔ a'+σ ∈ S1')
    · refine ⟨σ, hW, lock hW hS h h1 (fun N => ?_) right⟩
      obtain ⟨k, hk⟩ := far N
      refine ⟨_, hk, (two k _ c0S).1, ?_⟩
      rw [(two k _ c0S).2, g, ← (two1 k _ ((hS _).1 c0S)).2]
      rw [show a'-(2*k:ℕ)*m+σ = a'+σ-(2*k:ℕ)*m by ring]
    · have hS2 : ∀ i, i ∈ S ↔ i+(σ+m) ∈ S1 := fun i => by rw [← Fp i, hS, show i+m+σ = i+(σ+m) by ring]
      have hW2 : ∀ i, W (i+(σ+m)) = W i := fun i => by rw [← add_assoc, Wm, hW]
      refine ⟨σ+m, hW2, lock hW2 hS2 h h1 (fun N => ?_) right⟩
      obtain ⟨k, hk⟩ := far N
      refine ⟨_, hk, (two k _ c0S).1, ?_⟩
      have q := alt1 _ ((hS2 _).1 c0S)
      rw [show a'+(σ+m)-m = a'+σ by ring] at q
      rw [(two k _ c0S).2, show a'-(2*k:ℕ)*m+(σ+m) = a'+(σ+m)-(2*k:ℕ)*m by ring, (two1 k _ ((hS2 _).1 c0S)).2]
      tauto
end lock
/-- two cubes with the same periodic row have the same letter word -/
lemma cube_uniq {t t' : ℕ} (h : t ≤ t') (ht : t' ≤ R) {a p a' q k k' : ℤ} (hc : Cube H t a p) (hc' : Cube H t' a' q) (hW : ∀ i, Wt w a p k i = Wt w a' q k' i) (hq : q < 2*p) :
    p = q ∧ Same w a a' p := by
  have p0 := hc.1; have q0 := hc'.1
  have key : ∀ τ ≤ t, ∃ σ, (∀ i, Wt w a p k (i+σ) = Wt w a p k i) ∧ ∀ i, i ∈ Pt H a p k τ ↔ i+σ ∈ Pt H a' q k' τ := by
    intro τ
    induction τ with
    | zero =>
      intro _
      refine ⟨0, by simp, fun i => ?_⟩
      have s1 := H.sub (by omega) (mem_coe.1 hc.2.1.1); have s2 := H.sub (by omega) (mem_coe.1 hc.2.2.2.1.2.1)
      have s3 := H.sub (by omega) (mem_coe.1 hc'.2.1.1); have s4 := H.sub (by omega) (mem_coe.1 hc'.2.2.2.1.2.1)
      have m1 := Int.emod_nonneg (i-k) p0.ne'; have m2 := Int.emod_lt_of_pos (i-k) p0
      have m3 := Int.emod_nonneg (i+0-k') q0.ne'; have m4 := Int.emod_lt_of_pos (i+0-k') q0
      show a+(i-k)%p ∈ H.C 0 ↔ a'+(i+0-k')%q ∈ H.C 0
      rw [H.C0, mem_Icc, mem_Icc]; omega
    | succ τ ih =>
      intro hτ
      obtain ⟨σ, h1, h2⟩ := ih (by omega)
      have g := pstep ht hc' k' (τ := τ) (by omega)
      have e : Wt w a' q k' = Wt w a p k := funext fun i => (hW i).symm
      rw [e] at g
      have c0 : k ∈ Pt H a p k τ := by
        show a+(k-k)%p ∈ H.C τ; rw [sub_self, Int.zero_emod, add_zero]; exact H.anti (by omega) (by omega) (mem_coe.1 hc.2.1.1)
      refine lockstep p0 (fun i => ?_) (fun i => ?_) c0 h1 h2 (pstep (by omega) hc k (by omega)) g
      · unfold Wt; rw [show i+p-k = i-k+p by ring, Int.add_emod_right]
      · show a+(i+p-k)%p ∈ H.C τ ↔ a+(i-k)%p ∈ H.C τ; rw [show i+p-k = i-k+p by ring, Int.add_emod_right]
  obtain ⟨σ, h1, h2⟩ := key t le_rfl
  have only : ∀ i, i ∈ Pt H a p k t → (i-k)%p = 0 := by
    intro i hi
    have := hc.2.1.2.2.2 _ (mem_coe.2 hi)
    have m1 := Int.emod_nonneg (i-k) p0.ne'; have m2 := Int.emod_lt_of_pos (i-k) p0; omega
  have s := H.anti h ht
  have g1 : k'-σ ∈ Pt H a p k t := (h2 _).2 (by
    show a'+(k'-σ+σ-k')%q ∈ H.C t; rw [show k'-σ+σ-k' = 0 by ring, Int.zero_emod, add_zero]; exact s hc'.2.1.1)
  have g2 : k'+q-σ ∈ Pt H a p k t := (h2 _).2 (by
    show a'+(k'+q-σ+σ-k')%q ∈ H.C t; rw [show k'+q-σ+σ-k' = q by ring, Int.emod_self, add_zero]; exact s hc'.2.1.1)
  have r1 := Int.dvd_of_emod_eq_zero (only _ g1); have r2 := Int.dvd_of_emod_eq_zero (only _ g2)
  have r3 : p ∣ q := by have := dvd_sub r2 r1; rwa [show k'+q-σ-k-(k'-σ-k) = q by ring] at this
  obtain ⟨z, hz⟩ := r3
  have z1 : z = 1 := by
    have : 0 < z := by by_contra hn; have : p*z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p0.le (by omega); omega
    have : z < 2 := by by_contra hn; have : p*2 ≤ p*z := mul_le_mul_of_nonneg_left (by omega) p0.le; omega
    omega
  have pq : p = q := by rw [hz, z1, mul_one]
  refine ⟨pq, fun i i1 i2 => ?_⟩
  have u1 := hW (k'+i)
  have u2 := h1 (k'-σ+i)
  rw [show k'-σ+i+σ = k'+i by ring] at u2
  obtain ⟨c, hc⟩ := r1
  have e1 : (k'+i-k')%q = i := by rw [show k'+i-k' = i by ring]; exact Int.emod_eq_of_lt i1 (by omega)
  have e2 : (k'-σ+i-k)%p = i := by rw [show k'-σ+i-k = i+p*c by omega, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt i1 i2
  rw [u2] at u1; unfold Wt at u1; rw [e1, e2] at u1; exact u1
/-- the letters of two nearby cubes in one word give the same periodic row -/
lemma row_eq {c : ℤ → α} {k k' p q : ℤ} (p0 : 0 < p) (q0 : 0 < q) {f g : ℤ → α} (fp : ∀ i, f (i+p) = f i) (gp : ∀ i, g (i+q) = g i)
    (hf : ∀ i, k ≤ i → i < k+3*p → f i = c i) (hg : ∀ i, k' ≤ i → i < k'+3*q → g i = c i) {lo : ℤ} (l1 : k ≤ lo) (l2 : k' ≤ lo) (l3 : lo+p+q ≤ k+3*p) (l4 : lo+p+q ≤ k'+3*q) : ∀ i, f i = g i := by
  have red : ∀ {r : ℤ} {h : ℤ → α}, 0 < r → (∀ i, h (i+r) = h i) → ∀ i, h i = h (lo+(i-lo)%r) := by
    intro r h r0 hr i
    have e := Int.emod_add_mul_ediv (i-lo) r
    rcases Int.eq_nat_or_neg ((i-lo)/r) with ⟨m, hm | hm⟩
    · rw [← per_mul hr m (lo+(i-lo)%r)]; congr 1; rw [hm] at e; linarith
    · rw [← per_neg hr m (lo+(i-lo)%r)]; congr 1; rw [hm] at e; linarith
  have fq : ∀ i, f (i+q) = f i := by
    intro i
    have m1 := Int.emod_nonneg (i-lo) p0.ne'; have m2 := Int.emod_lt_of_pos (i-lo) p0
    have e := Int.emod_add_mul_ediv (i-lo) p
    obtain ⟨i0, h0⟩ : ∃ i0, i0 = lo+(i-lo)%p := ⟨_, rfl⟩
    have s1 : f (i+q) = f (i0+q) := by
      rcases Int.eq_nat_or_neg ((i-lo)/p) with ⟨m, hm | hm⟩
      · rw [← per_mul fp m (i0+q)]; congr 1; rw [hm] at e; linarith
      · rw [← per_neg fp m (i0+q)]; congr 1; rw [hm] at e; linarith
    rw [s1, red p0 fp i, ← h0, hf _ (by omega) (by omega), ← hg _ (by omega) (by omega), gp, hg _ (by omega) (by omega), hf _ (by omega) (by omega)]
  intro i
  have m1 := Int.emod_nonneg (i-lo) q0.ne'; have m2 := Int.emod_lt_of_pos (i-lo) q0
  rw [red q0 fq i, red q0 gp i, hf _ (by omega) (by omega), hg _ (by omega) (by omega)]
end RP
