From L3 Require Import b2_to_s3_walk d18_to_d26_hand e0_to_e0_fastphi e126_to_e402_gate e133_to_e240_wake e17_to_e54_endl e51_to_e107_sweep
 e54_to_e90_res e93_to_e191_boundary e98_frz0_to_wake r_to_t_count v07_to_xw2_touch.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e15_psi lin3e82_tok lin3e82_word lin3e51_vbf lin3e90_dig lin3e90_inv lin3e93_sweep.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e88_dec lin3e51_blife.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e126_frz2.
Import lin3e126_foldz lin3w58_desc lin3xs8_lad.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* hsL w i : the markers that the small register leaves between level w + i and level w; lbeh_train : lbeh is that train in front of tbeh. *)
Fixpoint hsL (w i : nat) : list N := match i with O => [] | S j => (6 * lin3e0_fastphi.LpF (w + S j))%N :: hsL w j end.
Lemma lbeh_train w P1 e g i r : lbeh w P1 e g i r = lin3d25_train.trainR (map N.to_nat (hsL w i)) (tbeh w P1 e g r).
Proof.
  induction i as [|i IH]; [reflexivity|]. cbn [hsL map lin3d25_train.trainR]. rewrite <- IH. unfold lbeh. cbn [lbody].
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq. replace (N.to_nat (6 * N.of_nat (Lp (w + S i)))) with (6 * Lp (w + S i)) by lia. reflexivity.
Qed.
