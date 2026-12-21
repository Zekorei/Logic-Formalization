import Logic.Foundations.Relations

namespace Logic

namespace Foundations

/- Definitions -/
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat

def add : Nat → Nat → Nat
  | Nat.zero, n => n
  | Nat.succ m, n => Nat.succ (add m n)

def mul : Nat → Nat → Nat
  | _a, Nat.zero => Nat.zero
  | a, Nat.succ b => add (mul a b) a

def le (a b : Nat) : Prop :=
  ∃ c : Nat, add a c = b

def lt (a b : Nat) : Prop :=
  le a.succ b

/-
  Theorems
-/

/- Zero is a left additive identity -/
theorem zero_add (n : Nat) :
    add Nat.zero n = n :=
  Nat.rec
    (motive := fun n => add Nat.zero n = n)
    (show add Nat.zero Nat.zero = Nat.zero by rfl)
    (fun k _ih =>
      show add Nat.zero (Nat.succ k) = Nat.succ k by rfl)
    n

/- Zero is a right additive identity -/
theorem add_zero (n : Nat) :
    add n Nat.zero = n :=
  Nat.rec
    (motive := fun n => add n Nat.zero = n)
    (show add Nat.zero Nat.zero = Nat.zero by rfl)
    (fun k ih =>
      show add (Nat.succ k) Nat.zero = (Nat.succ k) from
        congrArg Nat.succ ih)
    n

/- Addition with right successor -/
theorem add_right_succ {a b : Nat} :
    add a b.succ = (add a b).succ :=
  Nat.rec
    (motive := fun a =>
      ∀ b : Nat, add a b.succ = (add a b).succ)
    (fun b =>
      show add Nat.zero b.succ = (add Nat.zero b).succ by rfl)
    (fun k ih b =>
      show add k.succ b.succ = (add k.succ b).succ from
        congrArg Nat.succ (ih b))
    a b

/- Addition with left successor -/
theorem add_left_succ {a b : Nat} :
    add a.succ b = (add a b).succ := rfl

/- Addition is commutative -/
theorem add_comm {a b : Nat} :
    add a b = add b a :=
  Nat.rec
    (motive := fun a =>
      ∀ b : Nat, add a b = add b a)
    (fun b =>
      Eq.trans (zero_add b) (Eq.symm (add_zero b)))
    (fun _k ih b =>
      Eq.trans rfl
        (Eq.trans
          (congrArg Nat.succ (ih b))
          (Eq.symm add_right_succ)))
    a b

/- Addition is associative -/
theorem add_assoc {a b c : Nat} :
    add (add a b) c = add a (add b c) :=
  Nat.rec
    (motive := fun a =>
      ∀ b c : Nat, add (add a b) c = add a (add b c))
    (fun b c =>
      show add (add Nat.zero b) c = add Nat.zero (add b c) by rfl)
    (fun k ih b c =>
      show add (add k.succ b) c = add k.succ (add b c) from
        congrArg Nat.succ (ih b c))
    a b c

/- Injectivity of the successor function -/
theorem succ_inj {a b : Nat} :
    a.succ = b.succ → a = b :=
  Nat.succ.inj

/- Zero is not a successor -/
theorem zero_is_not_a_succ {n : Nat} :
    Nat.zero ≠ Nat.succ n :=
  fun h => Nat.noConfusion h

/- A number is not a successor of itself -/
theorem succ_is_not_itself {n : Nat} :
    n ≠ n.succ :=
  Nat.rec
    (motive := fun n =>
      n ≠ n.succ)
    zero_is_not_a_succ
    (fun _k ih nh =>
      ih (succ_inj nh))
    n

theorem add_one_is_succ_left (n : Nat) :
    add Nat.zero.succ n = n.succ := by rfl

theorem add_one_is_succ_right (n : Nat) :
    add n Nat.zero.succ = n.succ :=
  Eq.trans add_comm (add_one_is_succ_left n)

/- Equality is preserved by cancelling the same natural number quantity from both sides -/
theorem add_cancel_right {a b c : Nat} :
    add a c = add b c → a = b :=
  Nat.rec
    (motive := fun c =>
      ∀ a b : Nat, add a c = add b c → a = b)
    (fun a b h =>
      Eq.trans (Eq.symm (add_zero a))
        (Eq.trans h (add_zero b)))
    (fun _k ih a b h =>
      ih a b (Nat.succ.inj (
        Eq.trans (Eq.symm add_right_succ)
          (Eq.trans h add_right_succ))))
    c a b

theorem add_cancel_left {a b c : Nat} :
    add c a = add c b → a = b :=
  fun h => add_cancel_right (Eq.trans add_comm
    (Eq.trans h add_comm))

/- Equality is preserved by adding a natural number to the right -/
theorem add_right {a b c : Nat} :
    a = b → add a c = add b c :=
  congrArg (fun n => add n c)

/- Equality is preserved by adding a natural number to the left -/
theorem add_left {a b c : Nat} :
    a = b → add c a = add c b :=
  fun h => Eq.trans add_comm
  (Eq.trans (add_right h) add_comm)

/-
The other (much easier) way to prove it

theorem addition_left' (a b c : Nat) :
    a = b → add c a = add c b :=
  congrArg (fun n => add c n)
-/

/- Every natural number is either 0 or a successor of one -/
theorem zero_or_succ (n : Nat) :
    n = Nat.zero ∨ ∃ k : Nat, n = k.succ :=
  Nat.rec
    (motive := fun n =>
      n = Nat.zero ∨ ∃ k : Nat, n = k.succ)
    (Or.inl rfl)
    (fun k _ih =>
      Or.inr (Exists.intro k rfl))
    n

/- 0 is the right multiplicative annihilator -/
theorem mul_zero (n : Nat) :
    mul n Nat.zero = Nat.zero :=
  rfl

/- 0 is the left multiplicative annihilator -/
theorem zero_mul (n : Nat) :
    mul Nat.zero n = Nat.zero :=
  Nat.rec
    (motive := fun n =>
      mul Nat.zero n = Nat.zero)
    (show mul Nat.zero Nat.zero = Nat.zero by rfl)
    (fun k ih => Eq.trans
      rfl
      (Eq.trans
        (add_right ih)
        rfl))
    n

/- 1 (succ 0) is the right multiplicative identity -/
theorem mul_one (n : Nat) :
    mul n Nat.zero.succ = n :=
  rfl

/- 1 is the left multiplicative identity -/
theorem one_mul (n : Nat) :
    mul Nat.zero.succ n = n :=
  Nat.rec
    (motive := fun n =>
      mul Nat.zero.succ n = n)
    (show mul Nat.zero.succ Nat.zero = Nat.zero by rfl)
    (fun k ih => calc
      mul Nat.zero.succ k.succ
        = add (mul Nat.zero.succ k) Nat.zero.succ := rfl
      _ = add k Nat.zero.succ := by
        exact add_right ih
      _ = k.succ := add_one_is_succ_right k)
    n

/- Multiplication distributes over addition -/
theorem right_distrib {a b c : Nat} :
    mul a (add b c) = add (mul a b) (mul a c) :=
  Nat.rec
    (motive := fun b =>
      ∀ a c : Nat, mul a (add b c) = add (mul a b) (mul a c))
    (fun a c =>
      show mul a (add Nat.zero c) = add (mul a Nat.zero) (mul a c) by rfl)
    (fun k ih a c => calc
      mul a (add k.succ c)
        = add (mul a (add k c)) a := rfl
      _ = add (add (mul a k) (mul a c)) a := by
        exact add_right (ih a c)
      _ = add (mul a k) (add (mul a c) a) := by
        exact add_assoc
      _ = add (mul a k) (add a (mul a c)) := by
        exact add_left add_comm
      _ = add (add (mul a k) a) (mul a c) := by
        exact Eq.symm add_assoc
      _ = add (mul a k.succ) (mul a c) := rfl)
    b a c

/-
Original proof without any tactics or structured equality

theorem right_distrib' (a b c : Nat) :
    mul a (add b c) = add (mul a b) (mul a c) :=
  Nat.rec
    (motive := fun b =>
      ∀ a c : Nat, mul a (add b c) = add (mul a b) (mul a c))
    (fun a c =>
      show mul a (add Nat.zero c) = add (mul a Nat.zero) (mul a c) by rfl)
    (fun k ih a c =>
      Eq.trans (addition_right (mul a (add k c)) (add (mul a k) (mul a c)) a (ih a c))
      (Eq.trans (add_assoc (mul a k) (mul a c) a)
      (Eq.trans (addition_left (add (mul a c) a) (add a (mul a c)) (mul a k) (add_comm (mul a c) a))
        (Eq.symm (add_assoc (mul a k) a (mul a c))))))
    b a c
-/

/- Left distributivity of multiplication over addition -/
theorem left_distrib {a b c : Nat} :
    mul (add a b) c = add (mul a c) (mul b c) :=
  Nat.rec
    (motive := fun c =>
      ∀ a b : Nat, mul (add a b) c = add (mul a c) (mul b c))
    (fun a b =>
      show mul (add a b) Nat.zero = add (mul a Nat.zero) (mul b Nat.zero) by rfl)
    (fun k ih a b => calc
      mul (add a b) k.succ
        = add (mul (add a b) k) (add a b) := rfl
      _ = add (add (mul a k) (mul b k)) (add a b) := by
        exact add_right (ih a b)
      _ = add (mul a k) (add (mul b k) (add a b)) := by
        exact add_assoc
      _ = add (mul a k) (add (add (mul b k) a) b) := by
        exact add_left (Eq.symm add_assoc)
      _ = add (mul a k) (add (add a (mul b k)) b) := by
        exact add_left (add_right add_comm )
      _ = add (mul a k) (add a (add (mul b k) b)) := by
        exact add_left add_assoc
      _ = add (add (mul a k) a) (add (mul b k) b) := by
        exact Eq.symm add_assoc
      _ = add (mul a k.succ) (mul b k.succ) := rfl)
    c a b

/- Multiplication by a constant on the right preserves equality -/
theorem mul_right {a b c : Nat} :
    a = b → mul a c = mul b c :=
  Nat.rec
    (motive := fun c =>
      ∀ a b : Nat, a = b → mul a c = mul b c)
    (fun a b _h =>
      Eq.trans (mul_zero a) (Eq.symm (mul_zero b)))
    (fun k ih a b h => calc
      mul a k.succ
        = add (mul a k) a := rfl
      _ = add (mul b k) a := by
        exact add_right (ih a b h)
      _ = add (mul b k) b := by
        exact add_left h)
    c a b

/- Multiplicaiton is commutative -/
theorem mul_comm (a b : Nat) :
    mul a b = mul b a :=
  Nat.rec
    (motive := fun b =>
      ∀ a : Nat, mul a b = mul b a)
    (fun a => Eq.trans (mul_zero a) (Eq.symm (zero_mul a)))
    (fun k ih a => calc
      mul a k.succ
        = add (mul a k) a := rfl
      _ = add (mul k a) a := by
        exact add_right (ih a)
      _ = add (mul k a) (mul Nat.zero.succ a) := by
        exact add_left (Eq.symm (one_mul a))
      _ = mul (add k Nat.zero.succ) a := by
        exact Eq.symm left_distrib
      _ = mul k.succ a := by
        exact mul_right (add_one_is_succ_right k))
    b a

/- Multiplication by a successor on the left is definitional -/
theorem mul_left_succ (a b : Nat) :
    mul a.succ b = add (mul a b) b :=
  Eq.trans (mul_comm a.succ b)
    (Eq.trans rfl (add_right (mul_comm b a)))

/- Multiplication by a constant on the left preserves equality -/
theorem mul_left {a b c : Nat} :
    a = b → mul c a = mul c b :=
  fun h => Eq.trans (mul_comm c a)
    (Eq.trans (mul_right h) (Eq.symm (mul_comm c b)))

/- Multiplication is associative -/
theorem mul_assoc (a b c : Nat) :
    mul a (mul b c) = mul (mul a b) c :=
  Nat.rec
    (motive := fun c =>
      ∀ a b : Nat, mul a (mul b c) = mul (mul a b) c)
    (fun a b => calc
      mul a (mul b Nat.zero)
        = mul a Nat.zero := by
        exact mul_left (mul_zero b)
      _ = Nat.zero := by
        exact mul_zero a
      _ = mul (mul a b) Nat.zero := by
        exact mul_zero (mul a b))
    (fun k ih a b => calc
      mul a (mul b k.succ)
        = mul a (add (mul b k) b) := rfl
      _ = add (mul a (mul b k)) (mul a b) := by
        exact right_distrib
      _ = add (mul (mul a b) k) (mul a b) := by
        exact add_right (ih a b))
    c a b

/-
  These 4 properties show that `le` (≤) is a total ordering on `Nat`
-/

theorem zero_le :
    ∀ a : Nat, le Nat.zero a := by
  intro a
  exact ⟨a, rfl⟩

/- Less than or equal (≤) is reflexive -/
theorem le_refl {a : Nat} :
    le a a :=
  Exists.intro Nat.zero (add_zero a)

/- Le is transitive -/
theorem le_trans {a b c : Nat} :
    le a b → le b c → le a c :=
  fun h1 h2 =>
    Exists.elim h1 (fun w1 (hw1 : add a w1 = b) =>
    Exists.elim h2 (fun w2 (hw2 : add b w2 = c) =>
      show le a c from Exists.intro
        (add w1 w2)
        (show add a (add w1 w2) = c by calc
          add a (add w1 w2)
            = add (add a w1) w2 := Eq.symm add_assoc
          _ = add b w2 := add_right hw1
          _ = c := hw2)))

/- Le is anti-symmetric -/
theorem le_antisymm {a b : Nat} :
    le a b → le b a → a = b := by
  intro h1 h2
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  rcases zero_or_succ w1 with hz | ⟨p, hp⟩
  . calc
    a = add a Nat.zero := Eq.symm (add_zero a)
    _ = add a w1 := Eq.symm (add_left hz)
    _ = b := hw1

  . have hsum : Nat.zero = add w1 w2 := by
      apply add_cancel_left
      calc
        add a Nat.zero
          = a := add_zero a
        _ = add b w2 := Eq.symm hw2
        _ = add (add a w1) w2 := add_right (Eq.symm hw1)
        _ = add a (add w1 w2) := add_assoc

    have hsucc : Nat.zero = (add p w2).succ := by
      rw [hp] at hsum
      exact hsum

    contradiction

/-
Original term based proof

theorem le_antisymm' {a b : Nat} :
    le a b → le b a → a = b :=
  fun h1 h2 =>
    Exists.elim h1 (fun w1 (hw1 : add a w1 = b) =>
    Exists.elim h2 (fun w2 (hw2 : add b w2 = a) =>
      by cases zero_or_succ w1 with
      | inl hz =>
          exact Eq.trans (Eq.symm (add_zero a))
            (Eq.trans (Eq.symm (add_left hz)) hw1)
      | inr hs => exact
          Exists.elim hs (fun p (hp : w1 = p.succ) =>
            absurd
              (Eq.trans (add_cancel_left
                (show add a Nat.zero = add a (add w1 w2) by calc
                  add a Nat.zero
                    = a := add_zero a
                  _ = add b w2 := Eq.symm hw2
                  _ = add (add a w1) w2 := add_right (Eq.symm hw1)
                  _ = add a (add w1 w2) := add_assoc))
              (Eq.trans (add_right hp) rfl))
              (zero_is_not_a_succ (add p w2)))))
-/

/- Totality of le -/
theorem le_total {a b : Nat} :
    le a b ∨ le b a :=
  Nat.rec
    (motive := fun b =>
      ∀ a : Nat, le a b ∨ le b a)
    (fun a =>
      Or.inr (zero_le a))
    (fun k ih a => by
      rcases ih a with ⟨c, hc⟩ | ⟨c, hc⟩
      . have hs : add a c.succ = k.succ := by
          calc
            add a c.succ
              = (add a c).succ := add_right_succ
            _ = k.succ := congrArg Nat.succ hc
        exact Or.inl ⟨c.succ, hs⟩

      . rcases zero_or_succ c with hz | ⟨j, hj⟩
        . have hs : add a Nat.zero.succ = k.succ := by
            rw [hz] at hc
--          rw [add_zero] at hc -> gives hc : a = k
            calc
              add a Nat.zero.succ
                = a.succ := add_one_is_succ_right a
              _ = (add k Nat.zero).succ := congrArg Nat.succ (Eq.symm hc)
              _ = k.succ := congrArg Nat.succ (add_zero k)
          exact Or.inl ⟨Nat.zero.succ, hs⟩
        . have hs : a = add k.succ j := by
            calc
              a = add k c := Eq.symm hc
              _ = add k j.succ := add_left hj
              _ = (add k j).succ := add_right_succ
              _ = add k.succ j := (Eq.symm add_left_succ)
          exact Or.inr ⟨j, (Eq.symm hs)⟩)
    b a

/- addition preserves ordering (le) -/
theorem le_add {a b c : Nat} :
    le a b → le (add a c) (add b c) :=
  Nat.rec
    (motive := fun c =>
      ∀ a b : Nat, le a b → le (add a c) (add b c))
    (fun a b h => by
      obtain ⟨n, hn⟩ := h
      rw [Eq.symm (add_zero a)] at hn
      rw [Eq.symm (add_zero b)] at hn
      exact ⟨n, hn⟩)
    (fun k ih a b h => by
      obtain ⟨n, hn⟩ := ih a b h
      have hns : add (add a k.succ) n = add b k.succ := by
        calc
          add (add a k.succ) n
            = add (add a (add k Nat.zero.succ)) n := by
            congr; exact Eq.symm (add_one_is_succ_right k)
          _ = add (add (add a k) Nat.zero.succ) n := add_right (Eq.symm add_assoc)
          _ = add (add a k) (add Nat.zero.succ n) := add_assoc
          _ = add (add a k) (add n Nat.zero.succ) := add_left add_comm
          _ = add (add (add a k) n) Nat.zero.succ := Eq.symm add_assoc
          _ = add (add b k) Nat.zero.succ := by congr -- uses hn
          _ = add b (add k Nat.zero.succ) := add_assoc
          _ = add b k.succ := add_left (add_one_is_succ_right k)
      exact ⟨n, hns⟩)
    c a b

theorem le_add_le {a b c d : Nat} :
    le a b → le c d → le (add a c) (add b d) := by
  intro h1 h2
  unfold le at h1 h2
  obtain ⟨c1, h1⟩ := h1
  obtain ⟨c2, h2⟩ := h2
  have ha : add (add a c) (add c1 c2) = add b d := by
    calc
      add (add a c) (add c1 c2)
    _ = add a (add c (add c1 c2)) := add_assoc
    _ = add a (add (add c c1) c2) := by rw [add_assoc]
    _ = add a (add (add c1 c) c2) := by rw [@add_comm c c1]
    _ = add a (add c1 (add c c2)) := by rw [add_assoc]
    _ = add (add a c1) (add c c2) := by rw [add_assoc]
    _ = add b d := by rw [h1, h2]
  exact ⟨add c1 c2, ha⟩

theorem succ_preserves_le {a b : Nat} :
    le a b → le a.succ b.succ := by
  intro h
  have hc : le (add a Nat.zero.succ) (add b Nat.zero.succ) := le_add h
  rw [add_one_is_succ_right, add_one_is_succ_right] at hc
  exact hc

theorem le_succ {a b : Nat} :
    le a.succ b.succ → le a b := by
  intro h
  obtain ⟨c, hc⟩ := h
  have hs : (add a c).succ = b.succ := by
    calc
      (add a c).succ
        = add a.succ c := add_left_succ
      _ = b.succ := hc
  exact ⟨c, succ_inj hs⟩

theorem le_iff_succ {a b : Nat} :
    le a b ↔ le a.succ b.succ :=
  ⟨succ_preserves_le, le_succ⟩

theorem le_self_succ (a : Nat) :
    le a a.succ :=
  Exists.intro Nat.zero.succ (add_one_is_succ_right a)

theorem lt_irrefl {a : Nat} :
    ¬ lt a a := by
  intro nh
  unfold lt at nh
  have h : le a a.succ := le_self_succ a
  have h : a = a.succ := le_antisymm h nh
  exact succ_is_not_itself h

theorem lt_trans {a b c : Nat} :
    lt a b → lt b c → lt a c := by
  intro h1 h2
  unfold lt at h1 h2
  have e1 : le a.succ b.succ := le_trans h1 (le_self_succ b)
  have e2 : le a.succ c := le_trans e1 h2
  exact e2

theorem le_decomp {a b : Nat} :
    le a b → a = b ∨ lt a b := by
  intro h
  obtain ⟨c, hc⟩ := h
  rcases zero_or_succ c with hz | ⟨s, hs⟩
  . rw [hz] at hc
    have eq : a = b := Eq.trans (Eq.symm (add_zero a)) hc
    exact Or.inl eq

  . rw [hs] at hc
    have altb : add a.succ s = b := by
      calc
        add a.succ s
          = (add a s).succ := Eq.symm add_left_succ
        _ = add a s.succ := Eq.symm add_right_succ
        _ = b := hc
    exact Or.inr ⟨s, altb⟩

theorem lt_asymm {a b : Nat} :
    lt a b → ¬lt b a := by
  intro h hnc
  exact lt_irrefl (lt_trans h hnc)

theorem lt_trichotomy {a b : Nat} :
    lt a b ∨ a = b ∨ lt b a := by
  rcases le_total (a := a) (b := b) with hl | hr
  . rcases le_decomp hl with hle | hlle
    . exact Or.inr (Or.inl hle)
    . exact Or.inl hlle
  . rcases le_decomp hr with hre | hrle
    . exact Or.inr (Or.inl (Eq.symm hre))
    . exact Or.inr (Or.inr hrle)

theorem lt_cancel_succ {a b : Nat} :
    lt a.succ b.succ → lt a b := by
  intro h
  unfold lt at h
  rw [Iff.symm le_iff_succ] at h
  exact h

theorem lt_succ {a b : Nat} :
    lt a b → lt a.succ b.succ := by
  intro h
  unfold lt at h
  rw [le_iff_succ] at h
  exact h

theorem lt_add {a b c : Nat} :
    lt a b → lt (add a c) (add b c) := by exact le_add

theorem lt_add_left {a b c : Nat} :
    lt a b → lt (add c a) (add c b) := by
  intro h
  have h : lt (add a c) (add b c) := lt_add h
  rw [@add_comm a c, @add_comm b c] at h
  exact h

theorem lt_add_le {a b c d : Nat} :
    lt a b → le c d → lt (add a c) (add b d) := by
  intro hlt hle
  unfold lt at hlt
  exact le_add_le hlt hle

theorem le_add_lt {a b c d : Nat} :
    le a b → lt c d → lt (add a c) (add b d) := by
  intro hle hlt
  unfold lt at hlt
  have h := le_add_le hle hlt
  rw [add_right_succ] at h
  exact h

theorem lt_add_lt {a b c d : Nat} :
    lt a b → lt c d → lt (add a c) (add b d) := by
  intro h1 h2
  unfold lt at h1 h2
  unfold le at h1 h2
  obtain ⟨c1, h1⟩ := h1
  obtain ⟨c2, h2⟩ := h2
  have ha : add (add a c).succ (add c1 c2).succ = add b d := by
    calc
      add (add a c).succ (add c1 c2).succ
    _ = add (add a.succ c) (add c1 c2).succ := by rw [Eq.symm add_left_succ]
    _ = add (add a.succ c).succ (add c1 c2) := by
      rw [Eq.trans add_right_succ (Eq.symm add_left_succ)]
    _ = add (add a.succ c.succ) (add c1 c2) := by rw [add_right_succ]
    _ = add a.succ (add c.succ (add c1 c2)) := add_assoc
    _ = add a.succ (add (add c.succ c1) c2) := by rw [add_assoc]
    _ = add a.succ (add (add c1 c.succ) c2) := by rw [@add_comm c.succ c1]
    _ = add a.succ (add c1 (add c.succ c2)) := by rw [add_assoc]
    _ = add (add a.succ c1) (add c.succ c2) := by rw [add_assoc]
    _ = add b d := by rw [h1, h2]
  exact ⟨(add c1 c2).succ, ha⟩

theorem lt_not_zero :
    ∀ a : Nat, ¬ lt a Nat.zero := by
  intro a h
  unfold lt at h
  unfold le at h
  obtain ⟨c, hc⟩ := h
  exact zero_is_not_a_succ (Eq.symm hc)

theorem lt_iff_succ {a b : Nat} :
    lt a b ↔ lt a.succ b.succ :=
  ⟨succ_preserves_le, lt_cancel_succ⟩

theorem zero_lt_succ {a : Nat} :
    lt Nat.zero a.succ := succ_preserves_le (zero_le a)

/- Relation properties -/
theorem le_is_reflexive : IsReflexive le :=
  fun _ => le_refl

theorem le_is_transitive : IsTransitive le :=
  fun _ _ _ => le_trans

theorem le_is_antisymm : IsAntisymmetric le :=
  fun _ _ => le_antisymm

theorem le_is_total : IsTotal le :=
  fun _ _ => le_total

theorem le_is_partial_order : IsPartialOrder le :=
  ⟨le_is_reflexive, le_is_transitive, le_is_antisymm⟩

theorem le_is_total_order : IsTotalOrder le :=
  ⟨le_is_partial_order, le_is_total⟩

theorem lt_is_irreflexive : IsIrreflexive lt :=
  fun _ => lt_irrefl

theorem lt_is_transitive : IsTransitive lt :=
  fun _ _ _ => lt_trans

theorem lt_is_asymmetric : IsAsymmetric lt :=
  fun _ _ => lt_asymm

theorem lt_is_trichotomy : IsTrichotomy lt :=
  fun _ _ => lt_trichotomy

theorem lt_is_strict_partial_order : IsStrictPartialOrder lt :=
  ⟨lt_is_transitive, lt_is_irreflexive⟩

theorem lt_is_strict_total_order : IsStrictTotalOrder lt :=
  ⟨lt_is_strict_partial_order, lt_is_trichotomy⟩

/- Initial segment -/

/-
  An initial segment of the natural numbers `Nat` is the subset such that
  it contains exactly the first n numbers. In other words, it is the set of
  natural numbers `[n] = ℕᵢ = {i ∈ ℕ : i < n}`. Note that we index from 0.
-/
def InitialSegment (n : Nat) := {i : Nat // lt i n}

/- Notation -/
notation "Z" => Nat.zero
prefix:max "S" => Nat.succ
infix:50 "≤ₙ" => le
infix:50 "<ₙ" => lt
infixl:65 "+ₙ" => add
infixl:70 "×ₙ" => mul

end Foundations

end Logic
