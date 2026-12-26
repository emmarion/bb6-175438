From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e22_climb lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e28_crit lin3e28_merge lin3e35_wok lin3e493_head lin3e487_test lin3e493_slack lin3e493_word.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
    by (apply N.pow_le_mono_r;unfold h;lia).
 fold P in A,F.
 fold M in U. set (x:=Tv (winX p m)) in *. set (y:=Tv (winT p m)) in *.
 unfold mwin. cbv zeta. fold M.
 replace ((M+4-(M-x)) mod M) with y by (replace (M+4-(M-x)) with y by lia;symmetry;apply N.mod_small;lia).
 replace ((M-(M-x)) mod M) with x by (replace (M-(M-x)) with x by lia;symmetry;apply N.mod_small;lia).
 assert (T:crB4 (S P) (S h) y=true).
 { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
   assert (W:length (winT p m)=S h) by (rewrite <-L;unfold winT,winX;unfold body;rewrite !length_app,!altT_len;reflexivity).
   assert (O:lowW y (S h)=winT p m) by (unfold y;rewrite <-W;apply lowW_Tv;apply win_form;[exact FF|repeat constructor]).
   rewrite O. fold y M. lia. }
 assert (Z:(M-x) mod 4=0).
 { assert (W:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   replace (M-x) with ((4^N.of_nat (S h)-Tv (digit p m)-7)*4) by lia. apply N.Div0.mod_mul. }
 rewrite T,H,Z,R. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
 pose proof (LpN_lin (ka-1)). unfold h,P,PK,P0K,lK in *. repeat split;try reflexivity;lia.
Qed.
