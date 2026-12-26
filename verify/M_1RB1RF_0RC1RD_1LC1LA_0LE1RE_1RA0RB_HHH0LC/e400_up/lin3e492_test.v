From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3s7_blk lin3e22_climb.
Import ListNotations.
From L3 Require Import lin3e28_cert lin3e482_checkwin lin3e492_words lin3e492_map.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma residues n :
 let y:=number n in let M:=modulus n in
 (M-(2*y+2) mod M) mod M=Tv (eaW n) /\
 (4*Tv (eaW n)+8) mod M=Tv (ebW n) /\
 (y+3) mod M=Tv (ylW n) /\ y-1=Tv (ymW n).
Proof.
 intros y M. pose proof (number_bound n) as [L U]. fold y M in L,U.
 pose proof (number_eq n) as V. fold y in V.
 pose proof (power_scale n). pose proof (ea_val n).
 pose proof (eb_val n). pose proof (yl_val n).
 unfold M,modulus in *.
 rewrite N.mod_small by lia. rewrite N.mod_small by lia.
 split;[lia|]. split.
 - symmetry. apply (N.mod_unique _ _ 3);lia.
 - rewrite N.mod_small by lia. split;[lia|]. unfold y,number. lia.
Qed.
Lemma margins x q a b l r : 1<=x -> 8*q+7<=19342813113834066795298816*x ->
 3*a+2417851639229258349412352=3665463085071555657709125632*x+1473045688224174867218316 ->
 3*b+9671406556917033397649408=3520391986717800156744384512*x+5892182752896699468873288 ->
 3*l+2417851639229258349412352=24178516392292583494123520*x+2890254614731800090509376 ->
 3*r+9671406556917033397649408=3665463085071555657709125632*x+8726600605911949915455360 ->
 let M:=1237940039285380274899124224*x in
 a+4*q+7<=M /\ b+8*q+7<=M /\ l+4*q+7<=M /\ r+4*q+7<=M.
Proof. cbv zeta. intros. repeat split;lia. Qed.
Local Opaque Tv number ymW ylW eaW ebW wrW modulus.
Lemma test_late n q :
 (N.of_nat (2*(n+42)+(n+44)+2)<=q) ->
 8*q+7<=4^N.of_nat (n+42) ->
 wquick q (n+42) (n+44) 0 (number n)=true.
Proof.
 intros Q S0. pose proof (ending n) as E.
 assert (F:(number n mod 4 =? 3)=false).
 { apply N.eqb_neq. pose proof (N.div_mod (number n) 256 ltac:(lia)).
   pose proof (N.div_mod (number n) 4 ltac:(lia)). lia. }
 destruct (residues n) as (A & B & L & Y).
 unfold wquick. cbv zeta. change (p4 (S (n+44))) with (4^N.of_nat (S (n+44))).
 rewrite modulus_power,A,B,F,E,L,Y.
 assert (D:forall w, NF w -> length w=(n+44)%nat -> lowW (Tv w) (n+44)=w)
   by (intros w H J;rewrite <-J;apply lowW_Tv;exact H).
 rewrite (D _ (ea_nf n) (ea_len n)),(D _ (eb_nf n) (eb_len n)),
    (D _ (yl_nf n) (yl_len n)),(D _ (ym_nf n) (ym_len n)).
 rewrite ea_ok,eb_ok,yl_ok.
 pose proof S0 as Small.
 replace (n+42)%nat with (42+n)%nat in S0 by lia.
 rewrite Nat2N.inj_add,N.pow_add_r in S0.
 change (8*q+7<=19342813113834066795298816*4^N.of_nat n) in S0.
 destruct (margins _ _ _ _ _ _ (power_scale n) S0 (ea_val n) (eb_val n) (yl_val n) (wr_val n))
   as (Ha & Hb & Hl & Hr).
 assert (G:w3B (4*q) (ymW n)=true).
 { apply turn3. rewrite modulus_power. exact Hr. }
 rewrite G. rewrite !andb_true_iff,!Nat.leb_le,!N.leb_le.
 repeat split;try reflexivity;try assumption;try (clear;lia).
Qed.
