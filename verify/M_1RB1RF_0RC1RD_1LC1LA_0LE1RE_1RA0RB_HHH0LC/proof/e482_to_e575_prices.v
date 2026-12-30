(* One module retained under its original name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend e272_to_e424_suffix e28_to_e28_merge
 e28_to_xs8_can e35_to_e702_origin e40_to_e273_merge e424_to_e580_sound e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e581_prices.
Import lin3s7_blk lin3e510_cert lin3e531_head lin3e581_pair lin3e272_landing lin3zg_tail lin3e580_sound.
Theorem both_prices (n:nat) k h y :
 (1<=k<=h)%nat -> (4<=h)%nat -> 1<=N.of_nat n ->
 (2*k+h+2<=n)%nat -> 8*N.of_nat n+7<=4^N.of_nat k ->
 4*N.of_nat n+7<=y -> 8*y<4^N.of_nat (S h) -> price_end ((y+1) mod 64) ->
 let M:=4^N.of_nat (S h) in let a:=M-(2*y+2) in
 okW (lowW (y+5) h) -> okW (lowW a h) ->
 allGate n k h 0 y=true.
Proof.
 intros K H N0 J S0 L U R0 M a G F.
 unfold price_end in R0. assert (R:(y+1) mod 4=0) by (clear - R0;lia).
 assert (D:a mod 16=8).
 { destruct h;[lia|]. unfold a,M. unfold M in U.
   rewrite !pow4_S in U |- *. clear - R0 L U;lia. }
 pose proof (fresh_head y h (8*N.of_nat n) H R
    ltac:(rewrite Nat2N.inj_succ,N.pow_succ_r' in U;clear - U L;lia) D F ltac:(clear - U L;lia) ltac:(lia)) as W.
 unfold allGate,lin3e273_merge.gate. rewrite !orb_true_iff.
 destruct R0 as [R0|R0].
 - left;left. refine (quarter_win 0 n k h y K J S0 ltac:(clear - L;lia) U R F _ W).
   replace (y+1) with (y+5-4) by lia. exact (lighten (y+5) h ltac:(lia) ltac:(clear - R0;lia) G).
 - assert (T:forall t, (y+1) mod 64=residue t -> lin3e28_cert.gateT (carryB t) n k h 0 y=true).
   { intros t E. refine (quarter_gate (carryB t) 0 n k h y K J S0 ltac:(clear - L;lia) U R F _ W).
     exact (carry_test t n h y ltac:(lia) E G ltac:(clear - U L;lia)). }
   destruct R0 as [E|[E|E]].
   + left;right. exact (T CA E).
   + right;left. exact (T BA E).
   + right;right. exact (T DA E).
Qed.
End lin3e581_prices.
