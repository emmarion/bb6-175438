From BusyCoq Require BB62.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e503_back.
Import ListNotations.
From L3 Require Import lin3e12_unit2 lin3e12_inv2 lin3e35_wok lin3e38_win lin3e510_bottom.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma head_upper x h :
 (4<=h)%nat -> x<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 exists u, lowW x h=wNF (pD::u) /\ NF u /\ okW (wNF u) /\ Tv (wNF (pD::u))=x.
Proof.
 intros H B R O. destruct h as [|h];[lia|].
 set (u:=lowW (x/64) (h-3)).
 assert (E:lowW x h=wNF u).
 { replace h with (h-3+3)%nat at 1 by lia. rewrite lowW_app,(lowW_mod x 3).
   change (4^N.of_nat 4) with 256. rewrite R. reflexivity. }
 assert (T:lowW x (S h)=wNF (pD::u)).
 { cbn [lowW]. rewrite N.div_small by exact B. rewrite E. reflexivity. }
 assert (D:okW (wNF u)) by (rewrite T in O;exact (proj1 O)).
 exists u. split;[exact T|]. split;[apply NF_lowW|]. split;[exact D|].
 rewrite <-T. pose proof (Tv_lowW x (S h)) as V.
 assert (M:x mod 4=0).
 { pose proof (N.div_mod x 256 ltac:(lia)). symmetry. apply (N.mod_unique _ _ (64*(x/256)+32));lia. }
 rewrite M,N.add_0_r,N.mod_small in V;[exact V|rewrite Nat2N.inj_succ,N.pow_succ_r';lia].
Qed.
Theorem landing_upper P h c x :
 (4<=h<=P)%nat -> 4*N.of_nat (2*P+1)+7<=4^N.of_nat h ->
 (c mod 4=3)%Z ->
 Z.to_N ((AP P+4-(c-3)) mod mZ h)=x ->
 x<4^N.of_nat h -> x mod 256=128 -> okW (lowW x h) ->
 Wok2 P h c=true.
Proof.
 intros H B C Y X M O.
 destruct (head_upper x h ltac:(lia) X M O) as (u & E & F & A & T).
 assert (R:okW (wIn u)) by
   (apply (improve u [pB;pD;pD] [pB;pD;pDp] eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 assert (S0:okW (wOut u)) by
   (apply (improve u [pB;pD;pD] [pC;pB;pB;pDp] eq_refl eq_refl ltac:(vm_compute;split;congruence) F A)).
 destruct (ok_complete _ R) as (l & s & D). destruct (ok_complete _ S0) as (m & t & G).
 pose proof (okS_len _ _ _ D) as L. pose proof (okS_len _ _ _ G) as I.
 assert (W:length (wNF (pD::u))=h) by (rewrite <-E;apply lowW_length).
 assert (J:NF (wNF (pD::u))) by (rewrite <-E;apply NF_lowW).
 refine (Wok2_word P h c (pD::u) _ _ _ _ ltac:(lia) (proj2 H) C _ J W (okS_D _ _ _ D) (okS_D _ _ _ G) _ _).
 all: try (rewrite C,Y;exact (eq_sym T)).
 all: unfold wIn,wOut,wNF in L,I,W;rewrite length_app in L,I,W;cbn [length] in L,I,W;
   pose proof (pow4_Lp (length u+3)) as P1;pose proof (pow4_Lp (length u+4)) as P2;
   replace h with (S (length u+3)) in B by lia;
   replace (length u+4)%nat with (S (length u+3)) in I by lia;rewrite LpN_S in I;lia.
Qed.
