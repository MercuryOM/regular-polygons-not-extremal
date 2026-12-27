import Base
namespace A3.L
def dig (p i : ℕ) := (p >>> (54*i)) % 18014398509481984
def idx (i j : ℕ) := 35*i+j
def pairs (f : ℕ → ℕ → Bool) := every (fun j => every (fun i => f i j) j) 35
theorem pair_ok {f : ℕ → ℕ → Bool} (h : pairs f = true) {i j : Fin 35} (a : i < j) :
    f i j = true := every_ok (every_ok h j.isLt) a
def pos (x y a b c : ℕ) :=
  dig x b * dig y c + dig x c * dig y a + dig x a * dig y b
def side (x y a b c : ℕ) := decide (pos x y a c b < pos x y a b c)
def opp (x y a b i j : ℕ) := side x y a b i != side x y a b j
def clash (x y a b i j : ℕ) :=
  (side x y a b i && side x y a j b || side x y a i b && side x y a b j) &&
  (side x y i j a && side x y i b j || side x y i a j && side x y i j b)
def checked (x y a b c : ℕ) := pairs fun i j => !c.testBit (idx i j) || clash x y a b i j
def gap (x y : ℕ) := (x-y)+(y-x)
def sqD (x y i j : ℕ) := 100000^2 * (gap (dig x i) (dig x j) ^ 2 + gap (dig y i) (dig y j) ^ 2)
def sizes (x y : ℕ) (w : ℕ → ℕ → ℕ) := pairs fun i j =>
  decide (0 < w i j ∧ (w i j)^2 ≤ sqD x y i j ∧ sqD x y i j < (w i j+1)^2)
def generic (x y : ℕ) := pairs fun i j => every (fun k =>
  decide (i = k ∨ j = k ∨ pos x y i j k ≠ pos x y i k j)) 35
def cert (w : ℕ → ℕ → ℕ) (a b p q : ℕ) :=
  decide (144530000000000000001*(w a b + 1) + 100000000000000000000*dig p a < 100000000000000000000*dig p b) &&
  pairs fun i j => q.testBit (idx i j) ||
    (decide (dig p i ≤ dig p j + w i j) && decide (dig p j ≤ dig p i + w i j))
end A3.L
