From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e503_back lin3e510_bottom lin3e40_w3 lin3e269_suffix.
Import ListNotations.
From L3 Require Import lin3e39_ncfz.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition baseB := [pB].
Lemma split_B x h :
 (5<=h)%nat -> x<4^N.of_nat h -> x mod 16=8 -> okW (lowW x h) ->
 exists u, lowW x h=(pD::u)++baseB /\ NF u /\ okW (u++baseB) /\ Tv ((pD::u)++baseB)=x.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (x/4) (h-1)).
 assert (E:lowW x h=u++baseB).
 { replace h with (h-1+1)%nat at 1 by lia. rewrite lowW_app,(lowW_mod x 1).
   change (4^N.of_nat 2)%N with 16. rewrite R. reflexivity. }
 assert (T:lowW x (S h)=(pD::u)++baseB).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 assert (D:okW (u++baseB)) by (rewrite T in O;exact (proj1 O)).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[exact D|].
 rewrite <-T. pose proof (Tv_lowW x (S h)) as V.
 assert (M:x mod 4=0).
 { pose proof (N.div_mod x 16 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (4*(x/16)+2));lia. }
 rewrite M,N.add_0_r,N.mod_small in V;[exact V|rewrite Nat2N.inj_succ,N.pow_succ_r';lia].
Qed.
Theorem next_landing P h c x :
 (5<=h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+0-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 16=8 -> okW (lowW x h) ->
 WokG (AP P) ucb3 P h c=true.
Proof.
 intros H B C Y X M O.
 destruct (split_B x h ltac:(lia) X M O) as (u & E & F & A & T).
 set (out:=[pB;pB]).
 assert (S0:okW (u++out)) by
   (apply (improve u baseB out eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 destruct (ok_complete _ A) as (l & s & D). destruct (ok_complete _ S0) as (m & t & G).
 rewrite ordinary_tests in D by (apply NF_app;split;[exact F|repeat constructor]).
 rewrite ordinary_tests in G by (apply NF_app;split;[exact F|repeat constructor]).
 pose proof (okGS_len _ _ _ D) as L. pose proof (okGS_len _ _ _ G) as I.
 assert (W:length ((pD::u)++baseB)=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF ((pD::u)++baseB)) by (rewrite <-E;apply NF_lowW).
 refine (WokG_word ucb3 P h c (pD::u) _ _ _ _ (proj2 H) C _ J W (okGS_D _ _ _ D) (okGS_D _ _ _ G) _ _).
 { change (Z.to_N ((AP P+0-(c-c mod 4)) mod mZ h)=Tv ((pD::u)++baseB)).
   rewrite C,Y;exact (eq_sym T). }
 all: rewrite length_app in L,I,W;unfold baseB,out in L,I,W;cbn [length] in L,I,W;
   pose proof (pow4_Lp (length u+1)) as P1;pose proof (pow4_Lp (length u+2)) as P2;
   replace h with (S (length u+1)) in B by lia;
   replace (length u+2)%nat with (S (length u+1)) in I by lia;rewrite LpN_S in I;lia.
Qed.
