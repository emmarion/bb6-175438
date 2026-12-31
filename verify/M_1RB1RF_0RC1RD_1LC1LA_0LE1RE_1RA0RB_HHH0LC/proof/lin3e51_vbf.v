From L3 Require Import e17_to_e54_endl.
From L3 Require r_to_t_count lin3c1_entry.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi.
Import lin3r_round lin3k_phi lin3e51_wakef.
From Coq Require Import List Arith NArith ZArith Bool.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fzr_split p : (2 <= p)%nat -> exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y.
Proof.
  intro Hp. destruct (lin3c1_entry.next_open (Some r_to_t_count.lin3t_round.tE) (p - 1) ltac:(lia)) as (Y & U & A & E).
  replace (S (p - 1)) with p in E by lia. injection A as A _. injection E as E _. rewrite <- fzr_eq in E. injection E as E.
  exists Y. exact (conj (eq_sym A) E).
Qed.
Definition bneedV (p : nat) : N := 8 * lin3b1_jump.LpN (p - 1) + 1 - 3 * N.of_nat p.
