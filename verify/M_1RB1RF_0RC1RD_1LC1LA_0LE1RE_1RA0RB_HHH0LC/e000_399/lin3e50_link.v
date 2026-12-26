From BusyCoq Require BB62 Helper.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s14_ltape lin3e50_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma left_split_gen LL n L0 l : left_split LL = Some (n, L0) -> den LL l = base (den L0 l) (N.to_nat n).
Proof.
  unfold left_split, base. destruct LL as [|[[] a] rest]; try discriminate.
  destruct (N.eqb_spec a 2) as [Ha|Ha].
  - subst a. destruct rest as [|[[] k] L0'];
      intro H; injection H as <- <-; reflexivity.
  - destruct (N.ltb_spec 2 a) as [Hb|Hb]; [|discriminate]. intro H. apply Some_pair_inj in H. destruct H as [<- <-]. cbn [den].
    replace (N.to_nat a) with (2 + N.to_nat (a - 2))%nat by lia. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Lemma reg_in LL RR Z ZL n L0 Fm s R' : left_split LL = Some (n, L0) ->
  strip (rle_cells (S0 :: flat (enc (fst (phiFN Fm s))) ++ tc (snd (phiFN Fm s)))) RR = Some R' ->
  sdenL (((C, LL, S1, RR), Z), ZL) = rden (Fm, s, n) (den L0 (den (matL ZL) 0inf)) (den R' (den (matI Z) 0inf)).
Proof.
  intros H1 H2. apply strip_spec in H2. subst RR.
  rewrite sdenL_eq. unfold rden. rewrite cfgR_eq, (left_split_gen _ _ _ _ H1), den_app, rle_cells_den. cbn [Str_app].
  rewrite Str_app_assoc. reflexivity.
Qed.
