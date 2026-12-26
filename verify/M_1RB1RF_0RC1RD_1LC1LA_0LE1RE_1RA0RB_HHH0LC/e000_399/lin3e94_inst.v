From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e89_tokj lin3e89_climb.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e94_reg.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bandTb (ka i j : nat) : bool := 4 * (KRv ka + 6 - tokJ ka i j) <=? 3 * (p2 (4 * pK ka + 4) - (24 * pK ka + 40)).
Lemma bandTb_ok ka i j : (3 <= ka)%nat -> (bandTb ka i j = true <-> bandT ka i j).
Proof.
  intro Hk. unfold bandTb, bandT. rewrite Z.leb_le, (KR_val ka Hk), p2_pow.
  assert (E : 4 ^ Z.of_nat (PK ka) = 2 ^ (4 * pK ka + 4)).
  { unfold PK, pK. change 4 with (2 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia. f_equal. lia. }
  rewrite E. replace (12 * Z.of_nat (PK ka) + 16) with (24 * pK ka + 40) by (unfold PK, pK; lia). reflexivity.
Qed.
