From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e22_climb lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e28_crit lin3e28_merge lin3e486_accept lin3e35_wok lin3e487_word lin3e487_ok.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
 replace ((M+4-(M-x)) mod M) with y by (replace (M+4-(M-x)) with y by lia;symmetry;apply N.mod_small;lia).
 replace ((M-(M-x)) mod M) with x by (replace (M-(M-x)) with x by lia;symmetry;apply N.mod_small;lia).
 assert (T:crB4 (S P) (S h) y=true).
 { unfold crB4. rewrite G. cbn [andb]. apply N.leb_le.
   assert (W:length (winT d m)=S h) by (rewrite <-L;unfold winT,winX;rewrite !prefix_len3;reflexivity).
   assert (O:lowW y (S h)=winT d m) by (unfold y;rewrite <-W;apply lowW_Tv;apply win_form;repeat constructor).
   rewrite O. fold y M. lia. }
 assert (Z:(M-x) mod 4=0).
 { assert (W:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   replace (M-x) with ((4^N.of_nat (S h)-Tv (digits3 d m)-7)*4) by lia. apply N.Div0.mod_mul. }
 rewrite T,H,Z,R. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le,!negb_true_iff,!N.eqb_neq.
 pose proof (LpN_lin (ka-1)). unfold h,P,PK,P0K,lK in *. repeat split;try reflexivity;lia.
Qed.
