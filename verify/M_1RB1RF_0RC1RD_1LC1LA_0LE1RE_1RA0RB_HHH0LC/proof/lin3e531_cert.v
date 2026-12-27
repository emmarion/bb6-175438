From L3 Require Import d40_to_r20_jumpc e272_to_e501_sheet e35_to_e36_word e38_to_e772_index e482_to_e492_test.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require lin3s7_blk.
Import lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e510_cert lin3e482_checkwin lin3e531_head.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem fresh_prices n k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=n ->
 N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 4=0 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 ->
 okW (lowW (y+1) h) -> okW (lowW a h) -> okW (lowW (a-4) h) ->
 wquick n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R M a D G F G2. fold M in U.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (Y:y mod 4=3).
 { pose proof (N.div_mod (y+1) 4 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ ((y+1)/4-1));(clear - E H H0 J K L M R U a;lia). }
 assert (B:a+2*y+2=M) by (unfold a,M in *;(clear - D E H J K L U Y;lia)).
 assert (X:(4*a+8) mod M=M-8*y).
 { symmetry. apply (N.mod_unique _ _ 3);lia. }
 pose proof (fresh_head y h (8*n) H R ltac:(clear - U E L;lia) D G2 ltac:(fold M a;clear - B L;lia) ltac:(lia)) as W.
 pose proof (second_ok a h D ltac:(fold M;clear - B;lia) F) as Q.
 destruct (ok_complete _ G) as (l & s & T). destruct (ok_complete _ F) as (m & r & P).
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb.
 pose proof (Tv_lowW (y+1) h) as Ty. fold M in Ta,Tb,Ty. rewrite X in Tb.
 assert (Va:Tv (lowW a h)<=a) by (clear - B Ta;rewrite (N.mod_small a M) in Ta by lia;lia).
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
