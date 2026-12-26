From L3 Require lin3e213_train lin3e476_step lin3e584_plan lin3e618_range lin3e686_select lin3e687_range lin3e687_row lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e476_step lin3e584_plan lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e687_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt lin3e546_gate.rootLimit lin3e606_gate.LevelInv.
From L3 Require Import lin3e618_range lin3e686_select lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 dbAt startDepth.
From L3 Require Import lin3e687_range lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e197_guard.minGap lin3e91_chain.thrD.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e472_room.finalQ.
Definition lowAt k z (t:bool) := dbAt k z+(if t then 20 else 19).
Definition highAt k z t := sizeLimit t (altitude k (S z)).
Definition affordable k z t u := lowAt k z t<=u<=highAt k z t.
Lemma bracket k z t u g :
 fitsDepth k z t u g <->
 affordable k z t u /\ (Z.of_nat g<=p4 (altitude k (S z)-3))%Z.
Proof.
 unfold fitsDepth,affordable,lowAt,highAt,reserve_at. destruct t;intuition lia.
Qed.
Lemma bracket_depth k z t u :
 z+6<=k -> affordable k z t u -> startDepth k (reserve_at t u)=z.
Proof.
 intros L A. apply (selects_depth k z t u 0 L). rewrite bracket. split;[exact A|].
 pose proof (four_pos (altitude k (S z)-3)). lia.
Qed.
