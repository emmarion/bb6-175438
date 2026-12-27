(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From Coq Require Znumtheory.
From L3 Require Import d40_to_r20_jumpc e17_to_f74_low e235_to_e538_residue e246_to_i25_sizes e272_to_e501_sheet e28_to_e272_landing e30_to_e40_chk
 e35_to_e36_word e38_to_e772_index e39_to_w08_pow e481_to_e597_fixed e522_to_e567_amount e534_to_e575_words e537_to_e575_mod.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e575_prices.
Import lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back lin3e510_cert lin3e531_head lin3e272_suffix lin3e272_gate lin3e28_crit lin3e575_freeze.
Local Open Scope N_scope.
Theorem frozen_prices (n:nat) k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=N.of_nat n ->
 N.of_nat (2*k+h+2)<=N.of_nat n -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=y -> 8*y<4^N.of_nat (S h) -> (y+1) mod 64=28 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 a mod 4=0 ->
 okW (lowW (y+5) h) -> okW (lowW a h) -> okW (lowW (a-4) h) ->
 frozenGate n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R0 M a D G F G2. fold M in U.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 assert (G0:freezeB n h (y+1)=true).
 { apply frozen_test;try assumption;[(clear - H;lia)|(clear - E H J K L M R0 U a;lia)]. }
 assert (R:(y+1) mod 4=0).
 { pose proof (N.div_mod (y+1) 64 ltac:(lia)). symmetry;apply (N.mod_unique _ _ (16*((y+1)/64)+7));(first [clear - D E L M R0; lia | clear - D E L M; lia | lia]). }
 assert (Y:y mod 4=3).
 { pose proof (N.div_mod (y+1) 4 ltac:(clear;lia)). symmetry;apply (N.mod_unique _ _ ((y+1)/4-1));(first [clear - E H H0 M R R0 U a; lia | clear; lia | lia]). }
 assert (B:a+2*y+2=M) by (unfold a,M in *;lia).
 assert (X:(4*a+8) mod M=M-8*y).
 { symmetry. apply (N.mod_unique _ _ 3);(first [clear - B D E L M U Y a; lia | clear - B D E L M Y; lia | lia]). }
 pose proof (fresh_head y h (8*N.of_nat n) H R ltac:(clear - U E L;(clear - E L M U; lia)) D G2 ltac:(fold M a;clear - B L;(clear - B L M a; lia)) ltac:((clear - B D E J M; lia))) as W.
 pose proof (second_ok a h D ltac:(fold M;clear - B;lia) F) as Q.
 destruct (ok_complete _ F) as (m & r & P).
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb.
 pose proof (Tv_lowW (y+1) h) as Ty. fold M in Ta,Tb,Ty. rewrite X in Tb.
 assert (Va:Tv (lowW a h)<=a) by (clear - B Ta;rewrite (N.mod_small a M) in Ta by (clear - B M a;lia);(clear - M Ta a;lia)).
 assert (Vy:Tv (lowW (y+1) h)<=y+1) by (clear - U Ty L;rewrite (N.mod_small (y+1) M) in Ty by lia;lia).
 assert (M1:2*y+2<M) by (clear - L U;lia).
 assert (M2:a<M) by (clear - B;lia).
 assert (M3:y+1<M) by (clear - L U;lia).
 unfold frozenGate,crB,crB4. cbv zeta. fold M.
 rewrite (N.mod_small (2*y+2) M) by exact M1. fold a. rewrite (N.mod_small a M) by exact M2.
 rewrite (N.mod_small (y+1) M) by exact M3. unfold M. rewrite <-(lowW_mod (4*a+8) h).
 rewrite Y. change (3=?3) with true. cbv iota. rewrite W,G0,(okS_okb _ _ _ P),Q.
 rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le. fold M. clear - Va Vy Tb K H J S0 B L U. repeat split;try reflexivity;lia.
Qed.
End lin3e575_prices.

Module lin3e575_gate.
Import lin3e20_zone lin3e481_width lin3e514_deficit lin3e229_hit lin3e531_accept Znumtheory lin3e567_class lin3e575_prices lin3e575_fit lin3e575_words
 lin3e272_gate lin3e575_mod.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e522_turn.stretched hitY lin3e252_amount.budget4 lin3e252_range.lift4 lin3e39_inst.lam3 lin3e39_inst.kap3K
 lin3e252_poly.weight4 lin3e39_inst.lamT lin3e39_inst.kapT.
Definition acceptsFrozen n x := exists h,
 frozenGate n h h 0 (Z.to_N x mod 4^N.of_nat (S h))=true.
Theorem frozen_history k a b j x :
 (60<=k)%nat -> (8<=2+2*a /\ b<=2+2*a /\ 4*j<=2+2*a)%nat ->
 let Y:=hitY (Pnx (upstairs k)) (diagonalAge k a b j) (diagonalAge k (a+2) (b+2) j) x in
 0<=Y -> acceptsFrozen (size4 k) Y.
Proof.
 intros K J Y X.
 destruct (fitted_width k (2+2*a) b j K J) as (t & r & w & B & Z0).
 set (h:=(k+r-1)%nat). exists h.
 destruct (frozen_space k t r w K B) as ((L & U & V & _) & G). fold h in L,U,V,G.
 destruct (amount4_fit k t r w K B) as (y & E & A & D).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z.
   replace (S h) with (k+r)%nat by (unfold h;lia). exact D. }
 pose proof (mod_price _ _ _ X (lin3e597_res.cross_regular k a b j x h w _ ltac:(lia) U Z0 E) ltac:(lia)) as R.
 destruct (frozen_words k t r w y B E M) as (W & S0 & T & F & C).
 rewrite R.
 refine (frozen_prices (size4 k) h h y ltac:(clear - L;lia) L _ _ _ _ M W S0 T F C).
 - clear - V. lia.
 - clear - V. lia.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z,radix_Z. exact G.
 - apply N2Z.inj_le. rewrite N2Z.inj_add,N2Z.inj_mul,nat_N_Z. exact A.
Qed.
End lin3e575_gate.
