From L3 Require lin3e424_suffix lin3e580_suffix.
From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back.
Import ListNotations.
From L3 Require Import lin3e510_cert lin3e531_head lin3e28_crit lin3e581_pair lin3e424_gate lin3e580_gate lin3e580_sound.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem both_prices (n:nat) k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=N.of_nat n ->
 N.of_nat (2*k+h+2)<=N.of_nat n -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=y -> 8*y<4^N.of_nat (S h) -> ((y+1) mod 64=44 \/ (y+1) mod 64=12) ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 ->
 okW (lowW (y+5) h) -> okW (lowW a h) -> okW (lowW (a-4) h) ->
 allGate n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R0 M a D G F G2. fold M in U.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (G0:lin3e424_suffix.adB n h (y+1)=true \/ lin3e580_suffix.cdB n h (y+1)=true).
 { apply both_tests;try assumption;[lia|lia]. }
 assert (R:(y+1) mod 4=0).
 { pose proof (N.div_mod (y+1) 64 ltac:(lia)). symmetry. destruct R0;[apply (N.mod_unique _ _ (16*((y+1)/64)+11))|apply (N.mod_unique _ _ (16*((y+1)/64)+3))];lia. }
 assert (Y:y mod 4=3).
 { pose proof (N.div_mod (y+1) 4 ltac:(lia)). symmetry;apply (N.mod_unique _ _ ((y+1)/4-1));lia. }
 assert (B:a+2*y+2=M) by (unfold a,M in *;lia).
 assert (X:(4*a+8) mod M=M-8*y).
 { symmetry. apply (N.mod_unique _ _ 3);lia. }
 pose proof (fresh_head y h (8*N.of_nat n) H R ltac:(clear - U E L;lia) D G2 ltac:(fold M a;clear - B L;lia) ltac:(lia)) as W.
 pose proof (second_ok a h D ltac:(fold M;clear - B;lia) F) as Q.
 destruct (ok_complete _ F) as (m & r & P).
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb.
 pose proof (Tv_lowW (y+1) h) as Ty. fold M in Ta,Tb,Ty. rewrite X in Tb.
 assert (Va:Tv (lowW a h)<=a) by (clear - B Ta;rewrite (N.mod_small a M) in Ta by lia;lia).
 assert (Vy:Tv (lowW (y+1) h)<=y+1) by (clear - U Ty L;rewrite (N.mod_small (y+1) M) in Ty by lia;lia).
 assert (M1:2*y+2<M) by (clear - L U;lia).
 assert (M2:a<M) by (clear - B;lia).
 assert (M3:y+1<M) by (clear - L U;lia).
 unfold allGate. apply orb_true_iff. right. unfold adGate,cdGate,crB,crB4. cbv zeta. fold M.
 rewrite (N.mod_small (2*y+2) M) by exact M1. fold a. rewrite (N.mod_small a M) by exact M2.
 rewrite (N.mod_small (y+1) M) by exact M3. unfold M. rewrite <-(lowW_mod (4*a+8) h).
 rewrite Y. change (3=?3) with true. cbv iota. rewrite W,(okS_okb _ _ _ P),Q.
 apply orb_true_iff. destruct G0 as [G0|G0];[left|right];rewrite G0,!andb_true_iff,!Nat.leb_le,!N.leb_le. all: fold M;clear - Va Vy Tb K H J S0 B L U;repeat split;try reflexivity;lia.
Qed.
