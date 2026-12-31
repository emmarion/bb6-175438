From L3 Require Import d18_to_d26_hand v07_to_xw2_touch.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump.
Import lin3k_phi lin3b1_jump.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3w58_desc lin3xs8_lad.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* hsL w i : the markers that the small register leaves between level w + i and level w; lbeh_train : lbeh is that train in front of tbeh. *)
Fixpoint hsL (w i : nat) : list N := match i with O => [] | S j => (6 * lin3b1_jump.LpN (w + S j))%N :: hsL w j end.
Lemma lbeh_train w P1 e g i r : lbeh w P1 e g i r = lin3d25_train.trainR (map N.to_nat (hsL w i)) (tbeh w P1 e g r).
Proof.
  induction i as [|i IH]; [reflexivity|]. cbn [hsL map lin3d25_train.trainR]. rewrite <- IH. unfold lbeh. cbn [lbody].
  rewrite LpN_eq. replace (N.to_nat (6 * N.of_nat (Lp (w + S i)))) with (6 * Lp (w + S i)) by lia. reflexivity.
Qed.
