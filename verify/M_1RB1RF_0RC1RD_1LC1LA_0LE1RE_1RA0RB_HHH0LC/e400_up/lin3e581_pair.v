From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e35_mwin lin3e503_back.
Import ListNotations.
From L3 Require Import lin3e17_abs lin3e575_pair lin3e424_suffix lin3e580_suffix.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shifted_suffix z h r x x' : (2<=h)%nat -> z mod 64=r -> r+4<64 ->
 lowW r 2=[x;pA] -> lowW (r+4) 2=[x';pD] ->
 exists v, length v=(h-2)%nat /\
   lowW z h=v++[x;pA] /\ lowW (z+4) h=v++[x';pD].
Proof.
 intros H Z0 T U V. set (a:=(h-2)%nat).
 exists (lowW (z/16) a). split;[apply lowW_length|].
 replace h with (a+2)%nat by (unfold a;lia).
 rewrite !lowW_app. change (4^N.of_nat 2) with 16.
 rewrite (lowW_mod z 2),(lowW_mod (z+4) 2).
 change (4^N.of_nat 3) with 64. rewrite Z0.
 pose proof (N.div_mod z 64 ltac:(lia)).
 assert (R:(z+4) mod 64=r+4) by (symmetry;apply (N.mod_unique _ _ (z/64));lia).
 rewrite R,U,V. split;[reflexivity|].
 rewrite (lowW_div4 a ((z+4)/16)),(lowW_div4 a (z/16)).
 rewrite !N.Div0.div_div. change (16*4) with 64.
 replace ((z+4)/64) with (z/64) by (apply (N.div_unique _ _ _ (r+4));lia). reflexivity.
Qed.
Lemma replaced n h y r x x' : (2<=h)%nat -> (y+1) mod 64=r -> r+4<64 ->
 lowW r 2=[x;pA] -> lowW (r+4) 2=[x';pD] ->
 okW (lowW (y+5) h) -> y+5+4*N.of_nat n+7<=4^N.of_nat (S h) ->
 exists v,length v=(h-2)%nat /\ lowW (y+1) h=v++[x;pA] /\
  Tv (v++[x';pDp])+4*N.of_nat n+7<=4^N.of_nat (S h) /\ okb (v++[x';pDp])=true.
Proof.
 intros H R A X Y V B. destruct (shifted_suffix _ h _ _ _ H R A X Y) as (v & L & E & D).
 replace (y+1+4) with (y+5) in D by lia.
 pose proof (Tv_lowW (y+5) h) as T. rewrite D in T,V.
 rewrite (N.mod_small (y+5) (4^N.of_nat (S h))) in T by lia.
 pose proof (improved_ok (v++[x'])) as F.
 rewrite <-!app_assoc in F. specialize (F V).
 destruct (ok_complete _ F) as (l & s & G).
 pose proof (proj2 (improve (v++[x']))) as J. rewrite <-!app_assoc in J.
 cbn [app] in G,J. exists v. rewrite J,(okS_okb _ _ _ G). repeat split;try assumption;lia.
Qed.
Lemma both_tests n h y :
 (2<=h)%nat -> ((y+1) mod 64=44 \/ (y+1) mod 64=12) ->
 okW (lowW (y+5) h) -> y+5+4*N.of_nat n+7<=4^N.of_nat (S h) ->
 adB n h (y+1)=true \/ cdB n h (y+1)=true.
Proof.
 intros H [R|R] V B.
 - left. destruct (replaced n h y 44 pB pA H R eq_refl eq_refl eq_refl V B) as (v & L & E & T & G).
   unfold adB. rewrite E,<-L,firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
   cbn [firstn skipn app]. rewrite app_nil_r,G, (proj2 (N.leb_le _ _) T). reflexivity.
 - right. destruct (replaced n h y 12 pD pC H R eq_refl eq_refl eq_refl V B) as (v & L & E & T & G).
   unfold cdB. rewrite E,<-L,firstn_app,skipn_app,Nat.sub_diag,firstn_all,skipn_all.
   cbn [firstn skipn app]. rewrite app_nil_r,G, (proj2 (N.leb_le _ _) T). reflexivity.
Qed.
