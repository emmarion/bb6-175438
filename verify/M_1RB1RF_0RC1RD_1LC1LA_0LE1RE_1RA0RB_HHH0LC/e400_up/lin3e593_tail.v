From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e15_cross lin3e503_price lin3e503_base lin3e503_back lin3e269_suffix.
Import ListNotations.
From L3 Require Import lin3e270_words.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ordinaryTail := [lin3k_phi.pA;pD;pB].
Lemma split_tail y h :
 (5<=h)%nat -> y<4^N.of_nat h -> y mod 256=200 -> okW (lowW y h) ->
 exists x n, let u:=lowW x n in
 lowW y h=(pD::u)++ordinaryTail /\ okW (u++ordinaryTail) /\ Tv ((pD::u)++ordinaryTail)=y.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (y/64) (h-3)).
 assert (E:lowW y h=u++ordinaryTail).
 { replace h with (h-3+3)%nat at 1 by lia. rewrite lowW_app,(lowW_mod y 3).
   change (4^N.of_nat 4)%N with 256. rewrite R. reflexivity. }
 assert (T:lowW y (S h)=(pD::u)++ordinaryTail).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 exists (y/64),(h-3)%nat. split;[exact T|]. split;[rewrite T in O;exact (proj1 O)|].
 fold u. rewrite <-T. apply full_value.
 - pose proof (N.div_mod y 256 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (64*(y/256)+50));lia.
 - rewrite Nat2N.inj_succ,N.pow_succ_r';lia.
Qed.
Lemma upgrade x n v :
 more (okGS ordinaryTail) (okGS v) ->
 okW (lowW x n++ordinaryTail) ->
 exists l s,okGS (lowW x n++v)=Some (l,s).
Proof.
 intros D W. destruct (ok_complete _ W) as (l & s & E).
 rewrite ordinary_tests in E by (apply NF_app;split;[apply NF_lowW|repeat constructor]).
 pose proof (follows x 0 n _ _ D) as F.
 assert (B:above_base x 0 n=lowW x n).
 { pose proof (base_split x 0 n) as L. cbn [lowW Nat.add] in L. rewrite app_nil_r in L. symmetry. exact L. }
 rewrite B,E in F. destruct (okGS (lowW x n++v)) as [[m t]|];[exists m,t;reflexivity|contradiction].
Qed.
