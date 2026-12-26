From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e35_mwin lin3e35_wok lin3e493_head lin3e493_slack.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition winX p m := body p m [pB;pC;lin3k_phi.pA].
Definition winT p m := body p m [pB;pB;pD].
Lemma body_tail p m t :
 body p m t=(p++altT [] m)++t.
Proof.
 unfold body. rewrite <-app_assoc,altT_app. reflexivity.
Qed.
Lemma win_values p m :
 Tv (winX p m)=4*Tv (digit p m)+28 /\
 Tv (winT p m)=Tv (winX p m)+4 /\ Tv (winT p m) mod 64=32.
Proof.
 unfold winX,winT,digit. rewrite !body_tail,!(lin3e92_wok.Tv_app (p++altT [] m)).
 set (a:=Tv (p++altT [] m)).
 change (a*64+156=4*(a*16+32)+28 /\ a*64+160=a*64+156+4 /\ (a*64+160) mod 64=32).
 split;[lia|]. split;[lia|]. rewrite N.add_comm,N.Div0.mod_add. reflexivity.
Qed.
Lemma win_form p m t : NF p -> NF t -> NF (body p m t).
Proof.
 intros F H. apply NF_app. split;[exact F|apply altT_NF;exact H].
Qed.
Lemma win_top p m h : safe_top p -> length (winX p m)=S h ->
 Tv (winX p m)+4^N.of_nat (S h)<=4^N.of_nat (S (S h)) /\
 (Tv (winX p m)/4^N.of_nat h) mod 4<>3.
Proof.
 intros H L. destruct H as (x & y & w & E & X & Y).
 unfold winX,body in *. rewrite E in L |- *.
 set (v:=w++altT [pB;pC;lin3k_phi.pA] m) in *.
 change (S (S (length v))=S h) in L.
 assert (A:S (length v)=h) by lia.
 pose proof (Tv_ub v) as V. rewrite A in V.
 change (Tv (x::y::v)+4^N.of_nat (S h)<=4^N.of_nat (S (S h)) /\
 (Tv (x::y::v)/4^N.of_nat h) mod 4<>3).
 cbn [Tv length]. rewrite A.
 rewrite !Nat2N.inj_succ,!N.pow_succ_r'.
 set (u:=4^N.of_nat h) in *.
 assert (D:tdg x*(4*u)+(tdg y*u+Tv v)=(tdg y+tdg x*4)*u+Tv v) by ring.
 rewrite D. split;[nia|].
 replace (((tdg y+tdg x*4)*u+Tv v)/u) with (tdg y+tdg x*4).
 - rewrite N.Div0.mod_add,N.mod_small by lia. lia.
 - apply (N.div_unique _ _ _ (Tv v));[lia|ring].
Qed.
Lemma window_accept j d q p m h : prefix_ok j d q p -> (3<=m)%nat -> length (winX p m)=S h ->
 okb (lowW (Tv (winT p m)) (S h))=true /\
 okb (lowW (4*Tv (winX p m)) (h+1))=true.
Proof.
 intros P M L. pose proof (proj1 (proj2 (proj2 P))) as D. assert (T:length (winT p m)=S h)
   by (rewrite <-L;unfold winT,winX;unfold body;rewrite !length_app,!altT_len;reflexivity).
 assert (C:forall t l s,okS t=Some(l,s) -> 4<=s ->
   exists a b, okS (body p m t)=Some(a,b)).
 { intros t l s R B. destruct (accept_body _ _ _ _ _ _ _ _ P M R) as (a & b & U & _). now exists a,b. }
 split.
 - rewrite <-T,lowW_Tv by (apply win_form;[exact D|repeat constructor]).
   destruct (C [pB;pB;pD] _ _ eq_refl ltac:(lia)) as (a & b & E).
   exact (okS_okb _ _ _ E).
 - assert (F:NF (winX p m)) by (apply win_form;[exact D|repeat constructor]).
   assert (A:4*Tv (winX p m)=Tv (winX p m++[pD])).
   { rewrite Tv_app. change (4*Tv (winX p m)=Tv (winX p m)*4+0). lia. }
   rewrite A.
   assert (E:winX p m++[pD]=body p m [pB;pC;lin3k_phi.pA;pD]).
   { unfold winX. rewrite !body_tail,<-app_assoc. reflexivity. }
   destruct (C [pB;pC;lin3k_phi.pA;pD] _ _ eq_refl ltac:(lia)) as (a & b & O).
   rewrite <-E in O.
   destruct (winX p m) as [|x w];[discriminate|]. cbn [length] in L.
   change ((x::w)++[pD]) with ([x]++(w++[pD])).
   rewrite (lowW_eq (h+1) [x] (w++[pD])).
   + cbn [app okS] in O. destruct (okS (w++[pD])) as [[u v]|] eqn:B.
     * exact (okS_okb _ _ _ B).
     * destruct x;discriminate.
   + inversion F;subst. apply Forall_app. split;[assumption|repeat constructor].
   + rewrite length_app. cbn [length]. lia.
Qed.
