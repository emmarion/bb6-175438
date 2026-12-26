From L3 Require lin3e20_zone lin3e584_plan lin3e628_space lin3e686_room lin3e687_plan lin3e687_row.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e584_plan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e686_room lin3e687_row.
Local Open Scope nat_scope.
Local Opaque lin3e546_gate.rootLimit lin3e606_gate.LevelInv.
From L3 Require Import lin3e687_plan lin3e628_space.
Local Open Scope nat_scope.
Local Opaque dbAt.
Definition earlyBand k z u := altitude k z+19<=u /\ u+3<=dbAt k z.
Lemma early_scale k z u :
 7<=k -> z+6<=k -> earlyBand k z u -> wide_scales4 (dbAt k z) u.
Proof.
 intros K L [A B].
 pose proof (proj1 (reserve_space k z K ltac:(lia))) as (H & _ & D).
 unfold wide_scales4. unfold PEof in D. destruct (touch_prices k z). lia.
Qed.
