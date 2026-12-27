From L3 Require Import e26_to_e485_digits e485_to_e497_words e92_to_e509_factor.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3s7_blk.
Import lin3k_phi lin3s7_blk lin3e92_wok lin3e486_third lin3e486_accept lin3e35_wok.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition winX d m := prefix_word3 d m [pB;pC;lin3k_phi.pA].
Definition winT d m := prefix_word3 d m [pB;pB;pD].
Lemma third_tail d m t :
 prefix_word3 d m t=(lead3 d++altT [] m)++t.
Proof.
 unfold prefix_word3. rewrite <-app_assoc,altT_app. reflexivity.
Qed.
Lemma win_values d m :
 Tv (winX d m)=4*Tv (digits3 d m)+28 /\
 Tv (winT d m)=Tv (winX d m)+4 /\ Tv (winT d m) mod 64=32.
Proof.
 unfold winX,winT,digits3. rewrite !third_tail,!(lin3e92_wok.Tv_app (lead3 d++altT [] m)).
 set (a:=Tv (lead3 d++altT [] m)).
 change (a*64+156=4*(a*16+32)+28 /\ a*64+160=a*64+156+4 /\ (a*64+160) mod 64=32).
 split;[lia|]. split;[lia|]. rewrite N.add_comm,N.Div0.mod_add. reflexivity.
Qed.
Lemma win_form d m t : NF t -> NF (prefix_word3 d m t).
Proof.
 intro H. apply NF_app. split;[apply lead_nf3|apply altT_NF;exact H].
Qed.
Lemma lead_pair d :
 exists x y w, lead3 d=x::y::w /\ tdg x<=2 /\ tdg y<=2.
Proof.
 do 12 (destruct d as [|d];[eexists _,_,_;split;[reflexivity|vm_compute;split;congruence]|]).
 eexists _,_,_;split;[reflexivity|vm_compute;split;congruence].
Qed.
Lemma win_top d m h : length (winX d m)=S h ->
 Tv (winX d m)+4^N.of_nat (S h)<=4^N.of_nat (S (S h)) /\
 (Tv (winX d m)/4^N.of_nat h) mod 4<>3.
Proof.
 intros L. destruct (lead_pair d) as (x & y & w & E & X & Y).
 unfold winX,prefix_word3 in *. rewrite E in L |- *.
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
