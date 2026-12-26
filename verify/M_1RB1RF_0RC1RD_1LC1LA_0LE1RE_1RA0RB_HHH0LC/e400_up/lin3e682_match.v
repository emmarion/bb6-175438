From L3 Require lin3e565_tail lin3e584_plan lin3e637_depth lin3e646_law lin3e653_site lin3e682_model lin3e682_roll lin3e682_site.
From Coq Require Import Arith Lia ZArith NArith.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e682_model lin3e565_tail lin3e584_plan lin3e637_depth lin3e653_site.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e566_law.thirdValue amount lin3e584_row.profile lin3e634_seed.next_input lin3e437_six.secondD lin3e653_find.limitAt lin3e653_find.lostAt.
From L3 Require Import lin3e682_site lin3e646_law.
Local Open Scope nat_scope.
Local Opaque liftCash dueAge point readingSite firstCash lin3e653_start.horizonX lin3e653_start.horizonY fourthAge.
From L3 Require Import lin3e682_roll.
Local Open Scope nat_scope.
Local Opaque fourthSite.
Theorem cutoff_back k :
 7<=k ->
 choose k (k-7) 4 (amount k 1) (thirdLength (fourthAge k)) (readingSite (fourthSite k))=
 readingSite (selected k).
Proof.
 intro K. unfold selected. destruct (k-7) eqn:E;[reflexivity|].
 assert (T:k=S n+7) by lia.
 destruct (funded_end k n T) as (_ & W & _ & Bills & _).
 pose proof (horizon_min n 10 ltac:(lia)) as X.
 rewrite (one_row k 1 n _ _ _ K (W 0 ltac:(lia)) (W 1 X)).
 cbn [locate]. apply many_rows;[exact K|lia|exact Bills].
Qed.
