From L3 Require lin3e653_site lin3e764_clock lin3e764_map lin3e783_fund lin3e784_clock lin3e784_model lin3e784_parent lin3e784_plain lin3e784_shift.
From Coq Require Import List Arith Lia NArith ZArith.
Import ListNotations.
From L3 Require Import lin3e764_clock lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e764_map lin3e784_clock lin3e784_parent lin3e783_fund.
Local Open Scope nat_scope.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e682_model.firstCash lin3e653_start.horizonX lin3e682_model.dueAge.
From L3 Require Import lin3e784_model.
Local Open Scope nat_scope.
Local Opaque lin3e634_seed.next_input lin3e781_fields.prior lin3e653_find.limitAt lin3e653_start.horizonY.
From L3 Require Import lin3e784_plain lin3e784_shift.
Local Open Scope nat_scope.
Theorem early_site k z :
 z+7<=k -> cutoffE k z=readE z (selectE k z).
Proof.
 intro L. rewrite plain_front by lia.
 pose proof (plain_progress k z z 0 (le_n _)) as H.
 rewrite Nat.add_0_r in H. rewrite H.
 pose proof (ordinary_tier k z) as T.
 unfold selectE. destruct (ordinary k z) as [m s].
 assert (R:readingZ z s=readE z s).
 { unfold readingZ,readE,dateE,stampE.
   rewrite (proj2 (Nat.ltb_lt (tier s) (4+z)) ltac:(lia)). reflexivity. }
 cbn [plainRows]. rewrite early_cash by lia. rewrite R.
 replace (4+z) with (3+S z) by lia.
 exact (shifted_read z k _ _ _ _ _ ltac:(lia)
    (proj1 (proj2 (prior_service k z (k-7-z) ltac:(lia))))).
Qed.
