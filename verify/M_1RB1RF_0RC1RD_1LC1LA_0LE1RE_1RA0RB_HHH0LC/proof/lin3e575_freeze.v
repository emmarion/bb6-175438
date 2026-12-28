From L3 Require Import c7_to_e531_head e272_to_e424_suffix e35_to_e702_origin e9_to_e16_pi.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3s7_blk lin3e575_pair.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e272_suffix lin3e575_pair.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_test n h y :
 (2<=h)%nat -> (y+1) mod 64=28 -> okW (lowW (y+5) h) ->
 y+5+4*N.of_nat n+7<=4^N.of_nat (S h) ->
 freezeB n h (y+1)=true.
Proof.
 intros H R V B. destruct (count_suffix _ h H R) as (v & L & E & D).
 replace (y+1+4) with (y+5) in D by lia.
 pose proof (Tv_lowW (y+5) h) as T. rewrite D in T,V.
 rewrite (N.mod_small (y+5) (4^N.of_nat (S h))) in T by (clear - B H R;lia).
 pose proof (improved_ok (v++[pB])) as F.
 rewrite <-!app_assoc in F. specialize (F V).
 destruct (ok_complete _ F) as (l & s & G).
 pose proof (proj2 (improve (v++[pB]))) as J. rewrite <-!app_assoc in J.
 unfold freezeB. rewrite E,<-L,firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
 cbn [firstn skipn app]. cbn [app] in G,J. rewrite app_nil_r,(okS_okb _ _ _ G),J.
 rewrite !andb_true_iff,N.leb_le.
 repeat split;try reflexivity;lia.
Qed.
