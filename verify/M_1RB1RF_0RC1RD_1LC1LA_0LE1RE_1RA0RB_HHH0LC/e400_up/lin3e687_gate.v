From L3 Require lin3e584_space lin3e597_height lin3e687_plan lin3e687_row.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e584_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e584_plan.amount lin3e642_pay.visits_left.
From L3 Require Import lin3e597_height lin3e687_row.
Local Open Scope nat_scope.
Local Opaque dbAt lin3e546_gate.rootLimit lin3e606_gate.LevelInv.
From L3 Require Import lin3e687_plan.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 dbAt.
From L3 Require Import lin3e597_height.
Local Open Scope nat_scope.
Local Opaque lin3e197_guard.minGap lin3e91_chain.thrD.
Lemma contact_increases k z :
 contactHeight k<=dbAt k z.
Proof.
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as A.
 pose proof (altitude_mono k 1 (S z) (le_n_S _ _ (Nat.le_0_l _))) as B.
 destruct (touch_prices k z) as [C D]. destruct (touch_prices k 0) as [F G].
 change (dbAt k 0<=dbAt k z). lia.
Qed.
