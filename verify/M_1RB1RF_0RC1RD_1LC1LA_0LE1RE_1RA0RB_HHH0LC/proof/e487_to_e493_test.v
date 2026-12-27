(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import d40_to_r20_jumpc e22_aend_to_aend e26_to_e485_digits e27_to_e28_merge e28_to_e272_landing e35_to_e36_word e485_to_e497_words
 e493_head_to_word e92_to_e509_factor.
From L3 Require lin3e487_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e487_ok.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e92_wok lin3e35_mwin lin3e486_accept lin3e35_wok lin3e487_word.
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
End lin3e487_ok.

Module lin3e487_test.
Import lin3s7_blk lin3e22_climb lin3e35_kap lin3e28_crit lin3e28_merge lin3e486_accept lin3e35_wok lin3e487_word lin3e487_ok.
Lemma merge_space ka : (10<=ka)%nat ->
 4*N.of_nat (2*PK ka+1)+7<=4^N.of_nat (ka+4) /\
 4*N.of_nat (S (PK ka))+11<=4^N.of_nat (S (ka+7)).
Proof.
 intro K. pose proof (P_l ka). pose proof (lK_4 ka ltac:(lia)).
 replace (N.of_nat (ka+4)) with (N.of_nat ka+4) by lia.
 replace (N.of_nat (S (ka+7))) with (N.of_nat ka+8) by lia.
 rewrite !N.pow_add_r. change (4^4) with 256. change (4^8) with 65536. lia.
Qed.
Lemma test3 ka d m :
 (10<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+7)%nat in let M:=4^N.of_nat (S (S h)) in
 mwin true (PK ka) (ka+4) h (M-Tv (winX d m))=true.
Proof.
 intros K D h M. set (P:=PK ka) in *.
 assert (L:length (winX d m)=S h) by (unfold winX,h;rewrite prefix_len3;cbn [length];lia).
 pose proof (window_accept _ _ _ L) as (G & H).
 pose proof (win_top _ _ _ L) as (U & V).
 destruct (win_values d m) as (E & B & R).
 pose proof (merge_space _ K) as (A & F). fold h P in A,F.
 fold M in U. set (x:=Tv (winX d m)) in *. set (y:=Tv (winT d m)) in *.
 unfold mwin. cbv zeta. fold M.
 replace ((M+4-(M-x)) mod M) with y by (replace (M+4-(M-x)) with y by (clear - B E F K M P R U V h x y; lia);symmetry;apply N.mod_small;(clear - B F K M P R U V h x y; lia)).
 replace ((M-(M-x)) mod M) with x by (replace (M-(M-x)) with x by (clear - E F K M P R U V h x y; lia);symmetry;apply N.mod_small;(clear - F K M P R U V h x y; lia)).
 assert (T:crB4 (S P) (S h) y=true).
 { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
   assert (W:length (winT d m)=S h) by (rewrite <-L;unfold winT,winX;rewrite !prefix_len3;reflexivity).
   assert (O:lowW y (S h)=winT d m) by (unfold y;rewrite <-W;apply lowW_Tv;apply win_form;repeat constructor).
   rewrite O. fold y M. (clear - B F K M P R U V h x y; lia). }
 assert (Z:(M-x) mod 4=0).
 { assert (W:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   replace (M-x) with ((4^N.of_nat (S h)-Tv (digits3 d m)-7)*4) by (clear - E K M R U V W h x y; lia). apply N.Div0.mod_mul. }
 rewrite T,H,Z,R. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
 pose proof (LpN_lin (ka-1)). unfold h,P,PK,P0K,lK in *. repeat split;try reflexivity;(first [clear - A F H0 K M R U V Z x y; lia | clear - K; lia | clear; lia | clear - F H0 K M R U V Z x y; lia | clear - A; lia | clear - F H0 K M R U V x y; lia | lia]).
Qed.
End lin3e487_test.

Module lin3e493_test.
Import lin3s7_blk lin3e22_climb lin3e35_kap lin3e28_crit lin3e28_merge lin3e35_wok lin3e493_head lin3e487_test lin3e493_slack lin3e493_word.
Lemma shared_test ka j d q p m : prefix_ok j d q p -> (5<=m)%nat ->
 (10<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+q)%nat in let M:=4^N.of_nat (S (S h)) in
 mwin true (PK ka) (ka+4) h (M-Tv (winX p m))=true.
Proof.
 intros C N0 K D h M. set (P:=PK ka) in *.
 pose proof (proj1 C) as Q.
 pose proof (proj1 (proj2 (proj2 C))) as FF.
 pose proof (proj1 (proj2 (proj2 (proj2 C)))) as TT.
 assert (L:length (winX p m)=S h) by (unfold winX,h;rewrite (plen _ _ _ _ _ _ C);cbn [length];lia).
 pose proof (window_accept j d q p m h C ltac:(lia) L) as (G & H).
 pose proof (win_top _ _ _ TT L) as (U & V).
 destruct (win_values p m) as (E & B & R).
 pose proof (merge_space _ K) as (A & F). assert (More:4^N.of_nat (S (ka+7))<=4^N.of_nat (S h))
    by (apply N.pow_le_mono_r;unfold h;(first [clear - Q; lia | clear; lia | lia])).
 fold P in A,F.
 fold M in U. set (x:=Tv (winX p m)) in *. set (y:=Tv (winT p m)) in *.
 unfold mwin. cbv zeta. fold M.
 replace ((M+4-(M-x)) mod M) with y by (replace (M+4-(M-x)) with y by (clear - B E F M R U h x y; lia);symmetry;apply N.mod_small;(clear - B F M More P R U h x y; lia)).
 replace ((M-(M-x)) mod M) with x by (replace (M-(M-x)) with x by (clear - E F M R U h x; lia);symmetry;apply N.mod_small;(clear - F M R U h x; lia)).
 assert (T:crB4 (S P) (S h) y=true).
 { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
   assert (W:length (winT p m)=S h) by (rewrite <-L;unfold winT,winX;unfold body;rewrite !length_app,!altT_len;reflexivity).
   assert (O:lowW y (S h)=winT p m) by (unfold y;rewrite <-W;apply lowW_Tv;apply win_form;[exact FF|repeat constructor]).
   rewrite O. fold y M. clear - B F K M More P R U V h x y;lia. }
 assert (Z:(M-x) mod 4=0).
 { assert (W:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   replace (M-x) with ((4^N.of_nat (S h)-Tv (digit p m)-7)*4) by (clear - E F M R W h x; lia). apply N.Div0.mod_mul. }
 rewrite T,H,Z,R. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
 pose proof (LpN_lin (ka-1)). unfold h,P,PK,P0K,lK in *. repeat split;try reflexivity;first [clear - K;lia|clear - Q;lia|clear - A F M Q R V Z x;lia|clear - A E F H0 K M More Q R U V Z x y;lia|lia].
Qed.
End lin3e493_test.
