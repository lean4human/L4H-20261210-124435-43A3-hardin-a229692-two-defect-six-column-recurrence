import Mathlib

abbrev HardinA229692.Row (q k : ℕ) := Fin k → Fin q

def HardinA229692.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k)) (r t : HardinA229692.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229692.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) : HardinA229692.Row q k → List (HardinA229692.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts => HardinA229692.bondDefects V r t + HardinA229692.bondDefects H t t + HardinA229692.tailDefects H V t ts

def HardinA229692.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) : List (HardinA229692.Row q k) → ℕ
  | [] => 0
  | r :: rs => HardinA229692.bondDefects H r r + HardinA229692.tailDefects H V r rs

def HardinA229692.horizontal : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun j : Fin 5 => (j.castSucc, j.succ)
def HardinA229692.antidiagonal : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun j : Fin 5 => (j.succ, j.castSucc)

def HardinA229692.Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

def HardinA229692.a (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 6 → Fin 3 =>
    @HardinA229692.Canonical (Fin n × Fin 6)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold HardinA229692.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 6 → Fin 3 =>
    HardinA229692.defects HardinA229692.horizontal HardinA229692.antidiagonal (List.ofFn fun i j => A (i, j)) = 2 ∧
    (@HardinA229692.Canonical (Fin n × Fin 6)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (HardinA229692.a (n + 12) : ℤ) = 75 * HardinA229692.a (n + 11) - 2145 * HardinA229692.a (n + 10)
      + 29368 * HardinA229692.a (n + 9) - 205200 * HardinA229692.a (n + 8)
      + 803115 * HardinA229692.a (n + 7) - 1842183 * HardinA229692.a (n + 6)
      + 2460375 * HardinA229692.a (n + 5) - 1771470 * HardinA229692.a (n + 4)
      + 531441 * HardinA229692.a (n + 3)
