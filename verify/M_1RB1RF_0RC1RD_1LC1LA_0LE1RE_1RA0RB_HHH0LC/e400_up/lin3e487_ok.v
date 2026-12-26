From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e35_mwin lin3e486_accept lin3e35_wok lin3e487_word.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma window_accept d m h : length (winX d m)=S h ->
 okb (lowW (Tv (winT d m)) (S h))=true /\
 okb (lowW (4*Tv (winX d m)) (h+1))=true.
Proof.
 intro L. assert (T:length (winT d m)=S h)
   by (rewrite <-L;unfold winT,winX;rewrite !prefix_len3;reflexivity).
 assert (C:forall t l s,okS t=Some(l,s) -> 4<=s ->
   exists a b, okS (prefix_word3 d m t)=Some(a,b)).
 { intros t l s R B. destruct (okS_alt _ _ _ R m) as (v & A & D).
   destruct (prefix_slack3 d _ _ _ A ltac:(lia)) as (a & b & U & _). now exists a,b. }
 split.
 - rewrite <-T,lowW_Tv by (apply win_form;repeat constructor).
   destruct (C [pB;pB;pD] _ _ eq_refl ltac:(lia)) as (a & b & E).
   exact (okS_okb _ _ _ E).
 - assert (F:NF (winX d m)) by (apply win_form;repeat constructor).
   assert (A:4*Tv (winX d m)=Tv (winX d m++[pD])).
   { rewrite Tv_app. change (4*Tv (winX d m)=Tv (winX d m)*4+0). lia. }
   rewrite A.
   assert (E:winX d m++[pD]=prefix_word3 d m [pB;pC;lin3k_phi.pA;pD]).
   { unfold winX. rewrite !third_tail,<-app_assoc. reflexivity. }
   destruct (C [pB;pC;lin3k_phi.pA;pD] _ _ eq_refl ltac:(lia)) as (a & b & O).
   rewrite <-E in O.
   destruct (winX d m) as [|x w];[discriminate|]. cbn [length] in L.
   change ((x::w)++[pD]) with ([x]++(w++[pD])).
   rewrite (lowW_eq (h+1) [x] (w++[pD])).
   + cbn [app okS] in O. destruct (okS (w++[pD])) as [[u v]|] eqn:B.
     * exact (okS_okb _ _ _ B).
     * destruct x;discriminate.
   + inversion F;subst. apply Forall_app. split;[assumption|repeat constructor].
   + rewrite length_app. cbn [length]. lia.
Qed.
