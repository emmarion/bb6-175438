From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e63_step lin3e72_ind lin3e71_step lin3e72_join lin3e69_stop lin3e69_seq.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma kOf_o m l : RealL (S m) l -> Nat.odd (S m) = true ->
  3 * (2 * Z.of_nat (lin3e63_step.kOf l) + Z.of_nat (S m) + 3 - 12) = 46 * (4 ^ Z.of_nat (S (S m)) - 1).
Proof.
  intros HR Ho. pose proof HR as (_ & HN & HL & _). assert (Hm : (1 <= S m)%nat) by lia.
  destruct (kOf_par (S m) l Hm HN HL) as [Kp _]. specialize (Kp Ho).
  pose proof (lev_pa (S m) l Hm HN HL) as Pa. pose proof (lev_a4 (S m) l Hm HN HL) as A4. lia.
Qed.
Lemma kOf_l2 : Z.of_nat (lin3e63_step.kOf (seqL 2)) = 1958.
Proof. pose proof (kOf_o 2 _ (memo_seq_closed 2) eq_refl) as H. change (4 ^ Z.of_nat 4) with 256 in H. lia. Qed.
