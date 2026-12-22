import Attractor.RunsLabels
open Finset Classical
noncomputable section
namespace Attractor.RC

variable {α : Type} {T U f g : ℤ → α} {u n m : ℕ} {a b c s t : ℤ} {d : Bool}

variable [Zero α]
def flag (T : ℤ → α) (u : ℕ) (d : Bool) (x : Lab α) :=
  ∃ s f, Long T u d s f ∧ x = lab T u d s f
def qval (a b : ℤ) (f : ℤ → α) := (b-a).toNat / per f
def rel (T : ℤ → α) (u : ℕ) (x y : Lab α) (q : ℕ) :=
  ∃ a b f, Med T u a b f ∧ x = lab T u false a f ∧ y = lab T u true b f ∧ q = qval a b f
structure Knows (T U : ℤ → α) (u : ℕ) : Prop where
  flags : ∀ d x, flag T u d x → flag U u d x
  triples : ∀ x y q, rel T u x y q → rel U u x y q

lemma agree_lab (h : lab T u d s f = lab U u d t g) :
    (∀ x, g (x+(t-s)) = f x) ∧
    ∀ i, -(8*(u:ℤ)) ≤ i → i < 0 → U (loc d s i+(t-s)) = T (loc d s i) := by
  constructor
  · intro x
    have eq := congrFun (congrArg Prod.fst h) (x-s)
    simp only [lab,sh] at eq
    rw [show x+(t-s) = t+(x-s) by ring,← eq]; congr 1; ring
  · intro i hi hj
    have eq := congrFun (congrArg Prod.snd h) (-1-i).toNat
    simp only [lab,if_pos (show (-1-i).toNat < 8*u by omega),
      show -1-↑(-1-i).toNat = i by omega] at eq
    rw [← loc_add,show s+(t-s) = t by ring]
    exact (congrArg (fun x : Lex (Bool × α) => (ofLex x).2) eq).symm

lemma same_len {a' b' : ℤ} (h : Med T u a b f) (l : Med U u a' b' g)
    (e : lab T u false a f = lab U u false a' g)
    (r : lab T u true b f = lab U u true b' g)
    (q : qval a b f = qval a' b' g) : b-a = b'-a' := by
  have pe : per f = per g := by simpa [lab] using congrArg per (congrArg Prod.fst e)
  unfold qval at q
  rw [pe] at q
  have v := l.pat.pos
  have := h.lo
  have := l.lo
  have e1 := Nat.div_add_mod (b-a).toNat (per g)
  rw [q] at e1
  have e2 := Nat.div_add_mod (b'-a').toNat (per g)
  have e3 := Nat.mod_lt (b-a).toNat v
  have e4 := Nat.mod_lt (b'-a').toNat v
  have pp : Function.Periodic g ((b'-a')-(b-a)) := by
    intro x
    have H := (agree_lab e).1 (x-(a'-a))
    have G := (agree_lab r).1 (x-(a'-a))
    rw [show x-(a'-a)+(a'-a) = x by ring] at H
    rw [show x+((b'-a')-(b-a)) = x-(a'-a)+(b'-b) by ring,G,H]
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · have hh : per g ≤ ((b'-a')-(b-a)).toNat :=
      Nat.sInf_le (show ((b'-a')-(b-a)).toNat ∈ {k : ℕ | 0 < k ∧ Function.Periodic g (k:ℤ)}
        from ⟨by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact pp⟩)
    omega
  · have hh : per g ≤ (-((b'-a')-(b-a))).toNat :=
      Nat.sInf_le (show (-((b'-a')-(b-a))).toNat ∈ {k : ℕ | 0 < k ∧ Function.Periodic g (k:ℤ)}
        from ⟨by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact pp.neg⟩)
    omega

lemma Med.transfer (h : Med T u a b f) (K : Knows T U u) :
    ∃ t, Copy T U (a-8*u) (b+8*u) t := by
  obtain ⟨a',b',g,l,e,r,q⟩ := K.triples _ _ _ ⟨a,b,f,h,rfl,rfl,rfl⟩
  have eq := same_len h l e r q
  refine ⟨a'-a,fun x hx hy => ?_⟩
  by_cases ha : x < a
  · simpa [loc] using (agree_lab e).2 (x-a) (by omega) (by omega)
  by_cases hb : x < b
  · rw [l.ok _ (by omega) (by omega),(agree_lab e).1,h.ok x (by omega) hb]
  · have z := (agree_lab r).2 (b-1-x) (by omega) (by omega)
    rw [show loc true b (b-1-x) = x by simp [loc],show b'-b = a'-a by omega] at z
    exact z

lemma Long.transfer (h : Long T u d s f) (K : Knows T U u) :
    ∃ t, (∀ i, -(8*(u:ℤ)) ≤ i → i < 64*(u:ℤ) →
      U (loc d s i+t) = T (loc d s i)) := by
  obtain ⟨s',g,l,e⟩ := K.flags _ _ ⟨s,f,h,rfl⟩
  refine ⟨s'-s,fun i hi hj => ?_⟩
  by_cases hn : i < 0
  · exact (agree_lab e).2 i hi hn
  rw [h.2 i (by omega) hj,← (agree_lab e).1,← loc_add,show s+(s'-s) = s' by ring]
  exact l.2 i (by omega) hj

lemma extend (h : Matches T f a b) :
    (∃ s, s ≤ a ∧ T (s-1) ≠ f (s-1) ∧ Matches T f s b) ∨
      (∀ x, x < b → T x = f x) := by
  by_cases l : ∀ x, x < b → T x = f x
  · exact .inr l
  push Not at l
  obtain ⟨x,hx,hn⟩ := l
  let F := (Icc x a).filter fun y => T y ≠ f y
  have hx' : x < a := lt_of_not_ge fun hh => hn (h x hh hx)
  have ne : F.Nonempty := ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hx'.le⟩,hn⟩⟩
  obtain ⟨hm,he⟩ := mem_filter.mp (F.max'_mem ne)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hm
  by_cases ab : a < b
  · have lt : F.max' ne < a := lt_of_not_ge fun hh => he (h _ hh (by omega))
    left
    refine ⟨F.max' ne+1,by omega,by simpa,fun y hy hy' => ?_⟩
    by_cases ya : a ≤ y
    · exact h y ya hy'
    · by_contra hh
      have := F.le_max' y (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hh⟩)
      omega
  · left
    let G := (Icc x (b-1)).filter fun y => T y ≠ f y
    have ng : G.Nonempty := ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,hn⟩⟩
    obtain ⟨hm',he'⟩ := mem_filter.mp (G.max'_mem ng)
    obtain ⟨hl',hr'⟩ := mem_Icc.mp hm'
    refine ⟨G.max' ng+1,by omega,by simpa,fun y hy hy' => ?_⟩
    by_contra hh
    have := G.le_max' y (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hh⟩)
    omega

lemma extendR (h : Matches T f a b) :
    (∃ t, b ≤ t ∧ T t ≠ f t ∧ Matches T f a t) ∨ (∀ x, a ≤ x → T x = f x) := by
  have hh : Matches (fun x => T (-1-x)) (fun x => f (-1-x)) (-b) (-a) :=
    fun x hx hy => h _ (by omega) (by omega)
  rcases extend hh with ⟨s,hs,hm,he⟩|l
  · exact .inl ⟨-s,by omega,by simpa [show -1-(s-1) = -s by ring] using hm,
      fun x hx hy => by simpa using he (-1-x) (by omega) (by omega)⟩
  · exact .inr fun x hx => by simpa using l (-1-x) (by omega)


lemma long_cover (K : Knows T U u) (h : Long T u d s f) (hm : m ≤ 48*u)
    (lo : ∀ x, a ≤ x → x < a+m → -(8*(u:ℤ)) ≤ idx d s x)
    (ok : ∀ x, a ≤ x → x < a+m → 0 ≤ idx d s x → T x = f x) :
    W T a m ∈ S U m := by
  obtain ⟨t,e⟩ := Long.transfer h K
  have use (y : ℤ) (l : -(8*(u:ℤ)) ≤ idx d s y) (r : idx d s y < 64*(u:ℤ)) :
      U (y+t) = T y := by
    simpa [show loc d s (idx d s y) = y by cases d <;> simp [loc,idx]] using e _ l r
  by_cases short : ∀ x, a ≤ x → x < a+m → idx d s x < 64*(u:ℤ)
  · have cp : Copy T U a (a+m) t := fun x l r => use x (lo x l r) (short x l r)
    exact cp.word le_rfl le_rfl
  push Not at short
  obtain ⟨x,l,r,hx⟩ := short
  let v : ℤ := per f
  have hv : 0 < v := by unfold v; exact_mod_cast h.1.pat.pos
  have hv' : v ≤ u := by unfold v; exact_mod_cast h.1.pat.le
  let z := if d then s-64*u else s
  let w := z+(a-z)%v
  have hw : z ≤ w ∧ w < z+v := by
    have := Int.emod_nonneg (a-z) hv.ne'
    have := Int.emod_lt_of_pos (a-z) hv
    unfold w
    omega
  have cp : Copy T U a (a+m) (w-a+t) := by
    intro y hy hy'
    have hy0 : 0 ≤ idx d s y := by cases d <;> simp [idx] at * <;> omega
    have yy : 0 ≤ idx d s (y+(w-a)) ∧ idx d s (y+(w-a)) < 64*(u:ℤ) := by
      cases d <;> simp [idx,z] at hw ⊢ <;> omega
    have hh := h.2 _ yy.1 yy.2
    rw [show loc d s (idx d s (y+(w-a))) = y+(w-a) by cases d <;> simp [loc,idx]] at hh
    rw [← add_assoc,use _ (by omega) yy.2,hh,ok _ hy hy' hy0]
    have pp : Function.Periodic (fun i => f (y-a+i)) v := by
      intro i
      dsimp only
      rw [← add_assoc]
      exact h.1.pat.rep _
    have ee := periodic_reduce pp z a
    change f (y-a+a) = f (y-a+w) at ee
    rw [show y+(w-a) = y-a+w by ring,← ee]; simp
  exact cp.word le_rfl le_rfl

lemma cover (K : Knows T U u) (orig : Padded n T) (pad : Padded n U) (hu : 0 < u)
    (ml : 24*u ≤ m) (mh : m ≤ 42*u) (w : RunWindow T u m a) :
    W T a (m+6*u) ∈ S U (m+6*u) := by
  obtain ⟨v,f,hv,hle,hp,H⟩ := w
  have F := mkPat hv hle hp
  have LL (s : ℤ) (hs : s ≤ a+8*u) (e : T (s-1) ≠ f (s-1))
      (ok : Matches T f s (s+64*u)) (z : Matches T f s (a+↑(m+6*u : ℕ))) :
      W T a (m+6*u) ∈ S U (m+6*u) := by
    have h : Long T u false s f := by
      refine ⟨⟨F,by simpa [loc],?_⟩,?_⟩ <;> intro i l r <;> simp [loc] <;>
        apply ok <;> omega
    apply long_cover K h (by omega)
    · simp [idx]; intros; omega
    · intro x hx hy hi
      exact z x (by simp [idx] at hi; omega) hy
  have RR (t : ℤ) (ht : a+m-2*u ≤ t) (e : T t ≠ f t)
      (ok : Matches T f (t-64*u) t) (z : Matches T f a t) :
      W T a (m+6*u) ∈ S U (m+6*u) := by
    have h : Long T u true t f := by
      refine ⟨⟨F,by simpa [loc],?_⟩,?_⟩ <;> intro i l r <;> simp [loc] <;>
        apply ok <;> omega
    apply long_cover K h (by omega)
    · simp [idx]; intros; omega
    · intro x hx hy hi
      exact z x hx (by simp [idx] at hi; omega)
  rcases extend (show Matches T f (a+8*u) (a+m-2*u) from H) with ⟨s,hs,e,l⟩|l
  · rcases extendR l with ⟨t,ht,e',r⟩|r
    · by_cases small : t < s+64*u
      · have med : Med T u s t f := ⟨F,by omega,small,e,e',r⟩
        obtain ⟨_,cp⟩ := med.transfer K
        exact cp.word (by omega) (by omega)
      by_cases endin : a+↑(m+6*u : ℕ) ≤ t
      · exact LL s hs e (fun x h j => r x h (by omega)) (fun x h j => r x h (by omega))
      · exact RR t ht e' (fun x h j => r x (by omega) j) (fun x h j => r x (by omega) j)
    · exact LL s hs e (fun x h _ => r x h) (fun x h _ => r x h)
  · rcases extendR (show Matches T f (a+8*u) (a+m-2*u) from H) with ⟨t,ht,e,r⟩|r
    · have h : ∀ x, x < t → T x = f x := fun x hx =>
        if h : a+8*u ≤ x then r x h hx else l x (by omega)
      exact RR t ht e (fun x _ j => h x j) (fun x _ j => h x j)
    · have all : ∀ x, T x = f x := fun x => if h : a+8*u ≤ x then r x h else l x (by omega)
      -- The only globally periodic padded text is the zero text.
      have cp : Copy T U a (a+↑(m+6*u : ℕ)) (n-a) := by
        intro x hx hy
        rw [pad.out _ (.inr (by omega)),all x,periodic_reduce hp n x,← all]
        have := Int.emod_nonneg (x-n) hv.ne'
        exact (orig.out _ (.inr (by omega))).symm
      exact cp.word le_rfl le_rfl

end Attractor.RC
