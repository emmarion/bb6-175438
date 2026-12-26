From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3d25_train lin3w_episodes lin3e82_word lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e51_wake lin3e50_btrain lin3e93_sweep lin3e204_body.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition headroom q := 16*q+24.
Definition postI I y := (4*I+4-Z.of_nat (y-2))%Z.
Definition restE z I r :=
 [S0]^^(6*Lp (z-1)) *> trainR (dts (z-1)) (Db *> [S0]^^(Z.to_nat (gdead z I)) *> mk6 *> r).
Lemma post_split y r : 3<=y -> postY y r = [S0]^^(y-2) *> mk6 *> r.
Proof.
 intro H. unfold postY. replace (y-2) with (S (y-3)) by lia.
 cbn [tl0 repeat app]. rewrite rs_repP. change (rs [T1;T0] r) with (S0 >> (mk6 *> r)).
 rewrite zeros_snoc'. reflexivity.
Qed.
Lemma mark q I :
 (16*Z.of_nat q+24 <= I)%Z ->
 vmk (KE,[0],q,I) (N.of_nat (headroom q)) =
 Some (KE,[0],S q,(4*I+4-Z.of_nat (headroom q))%Z).
Proof.
 intro H. unfold vmk. rewrite nat_N_Z. unfold lval,headroom. cbn [hv].
 destruct (bres_spec I) as (d & D & B).
 destruct (bres I) as [|[|[|[|a]]]];try lia;
 repeat match goal with |- context[(?u <=? ?v)%Z] => rewrite (proj2 (Z.leb_le u v) ltac:(lia)) end; reflexivity.
Qed.
