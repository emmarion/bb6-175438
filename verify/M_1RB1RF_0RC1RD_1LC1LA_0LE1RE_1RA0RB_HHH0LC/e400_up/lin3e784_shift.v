From L3 Require lin3e584_row lin3e637_depth lin3e653_find lin3e653_site lin3e682_site lin3e784_clock lin3e784_model.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e653_find lin3e584_row lin3e637_depth lin3e682_site.
Import ListNotations.
From L3 Require Import lin3e653_site.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_lvl.PL lin3e35_kap.PK lin3e35_kap.P0K lin3e83_law.Yq lin3e83_law.Bq lin3e224_class.magnify lin3e27_geo.muL lin3e39_inst.lamT lin3e39_inst.kapT lin3e530_ledger.passAt lin3e302_pure.factor lin3e555_order.gainAt.
From L3 Require Import lin3e784_clock.
Local Open Scope nat_scope.
Local Opaque profile lin3e584_plan.amount lin3e682_model.firstCash lin3e653_start.horizonX lin3e682_model.dueAge.
From L3 Require Import lin3e784_model.
Local Open Scope nat_scope.
Local Opaque lin3e634_seed.next_input lin3e781_fields.prior limitAt lin3e653_start.horizonY.
Lemma point_shift z k i r u :
 pointE z k (3+i) r u=readE z (Site (3+i) (profile k i) r u).
Proof. reflexivity. Qed.
Theorem shifted_read z k i b r m s :
 7<=k -> fundedRows (profile k) i r b 10 ->
 shiftedRows z k b (3+i) r m (readE z s)=readE z (locateE k i b r m s).
Proof.
 induction b as [|b IH] in i,r,m,s |- *;intros K Paid.
 - cbn [shiftedRows locateE]. rewrite age_above,point_shift.
   unfold update. destruct (limitAt (profile k i) r m <? m);reflexivity.
 - destruct Paid as (_ & _ & _ & _ & _ & W & _ & Y).
   pose proof (horizon_min b 10 ltac:(lia)) as U.
   cbn [shiftedRows locateE]. rewrite age_above,point_shift,
       (phase_five k i r K (W 0 ltac:(lia)) (W 1 U)).
   set (u:=limitAt (profile k i) r m).
   replace (u-5-4) with (u-9) by lia. change (S (3+i)) with (3+S i).
   rewrite <-IH by assumption.
   unfold update. destruct (u <? m);reflexivity.
Qed.
