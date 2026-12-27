(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import d40_to_r20_jumpc e19_chain_to_chain e22_aend_to_aend e272_to_e501_sheet e27_to_e28_merge e28_to_e272_landing e35_to_e36_word
 e38_to_e772_index e482_to_e492_test.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e512_head.
Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e9_inv lin3e35_mwin lin3e503_back lin3e19_head lin3e22_climb lin3e28_cert lin3e28_head.
Lemma carry_round a h : (4<=h)%nat -> a mod 1024=256 ->
 rndK 3 (lowW (a-4) h)=Some (lowW (a-12) h,8%nat).
Proof.
 intros H R. pose proof (N.div_mod a 1024 ltac:(lia)) as D. rewrite R in D.
 assert (A:(a-4) mod 1024=252) by (symmetry;apply (N.mod_unique _ _ (a/1024));lia).
 assert (B:(a-12) mod 1024=244) by (symmetry;apply (N.mod_unique _ _ (a/1024));lia).
 assert (C:(a-4)/256=(a-12)/256).
 { transitivity (4*(a/1024));[symmetry;apply (N.div_unique _ _ _ 252)|apply (N.div_unique _ _ _ 244)];(first [clear - A B D R; (clear - A B D R; lia) | clear; lia | lia]). }
 replace h with (h-4+4)%nat by (clear - A B D H R; lia). rewrite !lowW_app,(lowW_mod (a-4) 4),(lowW_mod (a-12) 4).
 change (4^N.of_nat 5) with 1024. change (4^N.of_nat 4) with 256. rewrite A,B,C.
 apply rndK_app;[apply NF_lowW|reflexivity].
Qed.
Lemma carry_head y h c :
 (4<=h)%nat -> (y+1) mod 4=0 -> y+1<4^N.of_nat h ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 1024=256 -> okW (lowW (a-12) h) -> a+c+7<=M -> 8<=c ->
 head1B 3 (lowW (y+1) h) c=true.
Proof.
 intros H R B M a A O V J. destruct h as [|h];[lia|].
 assert (E:M=4*4^N.of_nat (S h)) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 change (lowW (y+1) (S h)) with (pairOf (((y+1)/4^N.of_nat (S h)) mod 4)::lowW (y+1) h).
 rewrite N.div_small by lia. change (pairOf (0 mod 4)) with pD.
 set (v:=lowW (y+1) h). assert (L:length v=h) by apply lowW_length.
 assert (F:NF v) by apply NF_lowW.
 assert (T:Tv v=y+1).
 { pose proof (Tv_lowW (y+1) h) as D. rewrite R,N.add_0_r,N.mod_small in D by (clear - B;lia). exact D. }
 set (w:=rpf f0 1 v).
 assert (G:NF w).
 { unfold w. rewrite rpf_split. apply NF_app. split;[apply NF_rpu|].
   constructor;[destruct (lastb 1 v);reflexivity|constructor]. }
 pose proof (Tv_rp v 1%nat F ltac:(lia)) as U. fold w in U. rewrite L,T in U.
 change (2*N.of_nat 1+2) with 4 in U.
 assert (W:Tv w=a-4) by (unfold a;lia).
 assert (I:lowW (a-4) (S h)=w).
 { pose proof (lowW_Tv w G) as P. unfold w at 2 in P. rewrite rpf_length,L,W in P. exact P. }
 pose proof (carry_round a (S h) H A) as Q. rewrite I in Q.
 set (b:=lowW (a-12) (S h)) in *.
 assert (Z:length b=S h) by apply lowW_length.
 assert (Y:forallb nfz b=true).
 { apply forallb_forall. pose proof (NF_lowW (a-12) (S h)) as N. unfold NF in N. rewrite Forall_forall in N. exact N. }
 assert (D:12<=a) by (pose proof (N.div_mod a 1024 ltac:((clear; lia)));(clear - A B E H H0 J M R U V W a b w; lia)).
 assert (P:Tv b=a-12).
 { pose proof (Tv_lowW (a-12) (S h)) as X.
   assert (R4:(a-12) mod 4=0).
   { pose proof (N.div_mod a 1024 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ (256*(a/1024)+61));(first [clear - A B D E H H0 J M R U V W a b w; (first [clear - A B D E M R a; lia | clear - A B D E M R; lia | lia]) | clear; lia | lia]). }
   rewrite R4,N.add_0_r,N.mod_small in X by (fold M;(clear - A D E M a; lia)). exact X. }
 destruct (ok_complete _ O) as (l & s & X).
 unfold head1B. change (plo pD) with 1%nat. fold w. rewrite Q.
 destruct b as [|b r];[discriminate|]. rewrite (okS_okb _ _ _ X),Y,P,W,L.
 cbn [length] in Z. replace (length r) with h by lia. fold M.
 rewrite !andb_true_iff,!N.leb_le,N.eqb_eq. change (N.of_nat 8) with 8. repeat split;try apply Nat.eqb_refl;(first [clear - A B D E H J M U V W a w; lia | clear - J; lia | lia]).
Qed.
End lin3e512_head.

Module lin3e512_cert.
Import lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e510_cert lin3e482_checkwin lin3e512_head.
Theorem higher_prices n k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=n ->
 N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 1024=256 ->
 okW (lowW (y+1) h) -> okW (lowW a h) -> okW (lowW (a-12) h) ->
 wquick n k h 3 y=true.
Proof.
 intros K H N0 J S0 L U R M a D G F G2. fold M in U.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (Y:y mod 4=3).
 { pose proof (N.div_mod (y+1) 4 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ ((y+1)/4-1));(clear - D E L M R; lia). }
 assert (B:a+2*y+2=M) by (unfold a,M in *;(clear - D E H Y;lia)).
 assert (A:a mod 4=0).
 { pose proof (N.div_mod a 1024 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ (256*(a/1024)+64));(first [clear - B D E M a; lia | clear - B D E M; lia | lia]). }
 assert (X:(4*a+8) mod M=M-8*y).
 { symmetry. apply (N.mod_unique _ _ 3);(first [clear - A B D E L M R U Y a; lia | clear - A B D E L M R Y; lia | lia]). }
 pose proof (carry_head y h (8*n) H R ltac:(clear - U E L;(clear - E L M U; lia)) D G2 ltac:(fold M a;clear - B L;(clear - B L M a; lia)) ltac:((clear - A B D E J M R; lia))) as W.
 pose proof (second_ok a h A ltac:(fold M;clear - B;lia) F) as Q.
 destruct (ok_complete _ G) as (l & s & T). destruct (ok_complete _ F) as (m & r & P).
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb.
 pose proof (Tv_lowW (y+1) h) as Ty. fold M in Ta,Tb,Ty. rewrite X in Tb.
 assert (Va:Tv (lowW a h)<=a) by (clear - B Ta;rewrite (N.mod_small a M) in Ta by (clear - B M a;lia);(clear - M Ta a;lia)).
 assert (Vy:Tv (lowW (y+1) h)<=y+1) by (clear - U Ty L;rewrite (N.mod_small (y+1) M) in Ty by lia;lia).
 assert (M1:2*y+2<M) by (clear - L U;lia).
 assert (M2:a<M) by (clear - B;lia).
 assert (M3:y+1<M) by (clear - L U;lia).
 unfold wquick. cbv zeta. fold M.
 rewrite (N.mod_small (2*y+2) M) by exact M1. fold a. rewrite (N.mod_small a M) by exact M2.
 rewrite (N.mod_small (y+1) M) by exact M3. unfold M. rewrite <-(lowW_mod (4*a+8) h).
 rewrite Y. change (3=?3) with true. cbv iota. rewrite W,(okS_okb _ _ _ T),(okS_okb _ _ _ P),Q.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le. fold M. clear - Va Vy Tb K H J S0 B L U. repeat split;try reflexivity;lia.
Qed.
End lin3e512_cert.
