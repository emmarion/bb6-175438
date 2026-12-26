From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e15_cross lin3e503_back lin3e510_bottom lin3e15_inst lin3e40_w3 lin3e269_suffix.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition base3 := [lin3k_phi.pA;pD;pD;pD].
Lemma split_unit x h :
 (5<=h)%nat -> x<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 exists u, lowW x h=(pD::u)++base3 /\ NF u /\ okW (u++base3) /\ Tv ((pD::u)++base3)=x.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (x/256) (h-4)).
 assert (E:lowW x h=u++base3).
 { replace h with (h-4+4)%nat at 1 by lia. rewrite lowW_app,(lowW_mod x 4).
   change (4^N.of_nat 5)%N with 1024. rewrite R. reflexivity. }
 assert (T:lowW x (S h)=(pD::u)++base3).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 assert (D:okW (u++base3)) by (rewrite T in O;exact (proj1 O)).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[exact D|].
 rewrite <-T. pose proof (Tv_lowW x (S h)) as V.
 assert (M:x mod 4=0).
 { pose proof (N.div_mod x 1024 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (256*(x/1024)+192));lia. }
 rewrite M,N.add_0_r,N.mod_small in V;[exact V|rewrite Nat2N.inj_succ,N.pow_succ_r';lia].
Qed.
Theorem third_landing P h c x :
 (5<=h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+0-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 1024=768 -> okW (lowW x h) ->
 WokG (AP P) (ucz3 lin3k_phi.pA) P h c=true.
Proof.
 intros H B C Y X M O.
 destruct (split_unit x h ltac:(lia) X M O) as (u & E & F & A & T).
 set (out:=[lin3k_phi.pA;pD;pD;pD;pC]).
 assert (S0:okW (u++out)) by
   (apply (improve u base3 out eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 destruct (ok_complete _ A) as (l & s & D). destruct (ok_complete _ S0) as (m & t & G).
 rewrite ordinary_tests in D by (apply NF_app;split;[exact F|repeat constructor]).
 rewrite ordinary_tests in G by (apply NF_app;split;[exact F|repeat constructor]).
 pose proof (okGS_len _ _ _ D) as L. pose proof (okGS_len _ _ _ G) as I.
 assert (W:length ((pD::u)++base3)=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF ((pD::u)++base3)) by (rewrite <-E;apply NF_lowW).
 refine (WokG_word (ucz3 lin3k_phi.pA) P h c (pD::u) _ _ _ _ (proj2 H) C _ J W (okGS_D _ _ _ D) (okGS_D _ _ _ G) _ _).
 { change (Z.to_N ((AP P+0-(c-c mod 4)) mod mZ h)=Tv ((pD::u)++base3)).
   rewrite C,Y;exact (eq_sym T). }
 all: rewrite length_app in L,I,W;unfold base3,out in L,I,W;cbn [length] in L,I,W;
   pose proof (pow4_Lp (length u+4)) as P1;pose proof (pow4_Lp (length u+5)) as P2;
   replace h with (S (length u+4)) in B by lia;
   replace (length u+5)%nat with (S (length u+4)) in I by lia;rewrite LpN_S in I;lia.
Qed.
