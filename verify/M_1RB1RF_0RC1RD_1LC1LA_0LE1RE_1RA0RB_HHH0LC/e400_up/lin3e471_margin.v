From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e19_can.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e471_wake lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma head_bound q : (Z.of_nat (head_cost q)+20<=BQ q)%Z.
Proof.
 unfold head_cost,BQ. cbv zeta. rewrite mf_Z. polys q. rewrite mf_Z in *. lia.
Qed.
Lemma head_room p : frzroom KE p=Z.of_nat (6*Lp p).
Proof. unfold frzroom. cbn [isV]. rewrite LpN_eq. lia. Qed.
Lemma head_margin h q I p m :
 Mg (KE,[h],q,I) m -> (BQ q<=m)%Z -> (BQ q<=frzroom KE p)%Z ->
 h<=1 /\ (8<=lval [h] q I)%Z /\
 (2*lval [h] q I+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z /\
 head_cost q<=6*Lp p /\
 Mg (woke q p I) (frzM KE m (frzroom KE p)) /\
 (2*zl (woke q p I)=4*zl (KE,[h],q,I))%Z.
Proof.
 intros [H M] B R. pose proof (head_bound q). rewrite head_room in *.
 pose proof (p4S' q). pose proof (p4_pos q). pose proof (bres_lt I).
 unfold lval,woke,frzM,head_value. cbn [hv isV Mg zl].
 destruct h as [|[|h]]; [ | |lia]; cbn [Z.of_nat] in M |- *; repeat split;lia.
Qed.
Definition new_res b := if Nat.even b then 2 else 0.
Lemma head_res q I p :
 bres (head_value q I-Z.of_nat (6*Lp p))=new_res (bres I).
Proof.
 pose proof (LpN_m4 p) as L. rewrite LpN_eq in L.
 unfold head_value. destruct (bres_spec I) as (d & D & M).
 destruct (bres_spec (-2*I-4+8*p4 q-Z.of_nat (6*Lp p))) as (j & J & H).
 destruct (bres I) as [|[|[|[|b]]]];cbn [new_res Nat.even];lia.
Qed.
