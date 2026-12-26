From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e503_back.
Import ListNotations.
From L3 Require Import lin3e22_climb lin3e509_shift lin3e510_bottom lin3e482_checkwin.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma second_ok a h : a mod 4=0 -> a<4^N.of_nat (S h) ->
 okW (lowW a h) -> okb (lowW (4*a+8) h)=true.
Proof.
 intros D B W. pose proof (Tv_lowW a h) as V. rewrite D,N.add_0_r,N.mod_small in V by lia.
 set (u:=lowW a h) in *.
 assert (F:NF u) by apply NF_lowW.
 assert (A:okW (u++[pB])).
 { apply (improve u [] [pB] eq_refl eq_refl ltac:(vm_compute;split;congruence) F).
   rewrite app_nil_r. exact W. }
 assert (E:Tv (u++[pB])=4*a+8).
 { rewrite Tv_app,V. reflexivity. }
 rewrite <-E.
 assert (L:(h<=length (u++[pB]))%nat) by (rewrite length_app;unfold u;rewrite lowW_length;lia).
 assert (T:okW (lowW (Tv (u++[pB])) h)).
 { apply (retain_ok _ _ _ L). rewrite lowW_Tv by (apply NF_app;split;[exact F|repeat constructor]). exact A. }
 destruct (ok_complete _ T) as (l & s & X). exact (okS_okb _ _ _ X).
Qed.
Theorem by_prices n k h y :
 (1<=k<=h)%nat -> (3<=h)%nat ->
 N.of_nat (2*k+h+2)<=n -> 8*n+7<=4^N.of_nat k ->
 4*n+7<=y -> 8*y<4^N.of_nat (S h) -> y mod 256=189 ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW (y+3) h) -> okW (lowW a h) ->
 wquick n k h 0 y=true.
Proof.
 intros K H J S0 L U R M a G F. fold M in U.
 assert (E:M=4*4^N.of_nat h) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
 pose proof (N.div_mod y 256 ltac:(lia)) as D. rewrite R in D.
 assert (Y:y mod 4=1) by (symmetry;apply (N.mod_unique _ _ (64*(y/256)+47));lia).
 assert (B:a+2*y+2=M) by (unfold a,M in *;lia).
 assert (A:a mod 4=0).
 { replace a with ((4^N.of_nat h-128*(y/256)-95)*4) by lia. apply N.Div0.mod_mul. }
 clear D. assert (X:(4*a+8) mod M=M-8*y).
 { symmetry. apply (N.mod_unique _ _ 3);lia. }
 pose proof (swapped y h (4*n) ltac:(clear - H;lia) R ltac:(clear - U E;lia) F ltac:(fold M a;clear - B L;lia)) as W.
 pose proof (second_ok a h A ltac:(fold M;clear - B;lia) F) as Q.
 destruct (ok_complete _ G) as (l & s & T). destruct (ok_complete _ F) as (m & r & P).
 pose proof (Tv_lowW a h) as Ta. pose proof (Tv_lowW (4*a+8) h) as Tb.
 pose proof (Tv_lowW (y+3) h) as Ty. fold M in Ta,Tb,Ty. rewrite X in Tb.
 assert (Va:Tv (lowW a h)<=a) by (clear - B Ta;rewrite (N.mod_small a M) in Ta by lia;lia).
 assert (Vy:Tv (lowW (y+3) h)<=y+3) by (clear - U Ty L;rewrite (N.mod_small (y+3) M) in Ty by lia;lia).
 assert (M1:2*y+2<M) by (clear - L U;lia).
 assert (M2:a<M) by (clear - B;lia).
 assert (M3:y+3<M) by (clear - L U;lia).
 unfold wquick. cbv zeta. fold M.
 rewrite (N.mod_small (2*y+2) M) by exact M1. fold a. rewrite (N.mod_small a M) by exact M2.
 rewrite (N.mod_small (y+3) M) by exact M3. unfold M. rewrite <-(lowW_mod (4*a+8) h).
 rewrite Y,R,W,(okS_okb _ _ _ T),(okS_okb _ _ _ P),Q.
 change (1=?3) with false. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le. fold M. clear - Va Vy Tb K H J S0 B L U. repeat split;try reflexivity;lia.
Qed.
