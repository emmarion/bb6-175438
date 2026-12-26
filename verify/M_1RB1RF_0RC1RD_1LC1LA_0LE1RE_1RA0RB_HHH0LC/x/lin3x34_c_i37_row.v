From L3 Require lin3e20_zone lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e664_prefix lin3h32_line lin3i36_visit lin3x17_row lin3x34_c_h50_bridge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Open Scope nat_scope.
Local Notation viable := lin3e664_prefix.viable.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation towerV := lin3i36_visit.towerV.
Theorem rect_viable e W x U K : rowRect e W x U K -> viable e (x 0%nat).
Proof.
 intro R. pose proof R as (D & RA & _ & Hl & HW & Hin & Hok & _).
 split;[exact D|]. split;[exact (proj1 RA)|]. split.
 - unfold lin3e573_order.capital. rewrite (lin3x34_c_h50_bridge.base_mass e W x U K R). exact HW.
 - pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
   assert (M':lin3h32_line.massG e W (lin3h32_line.cfL (dlam e) 0 0) (x 0%nat)) by (rewrite lin3h32_line.cf_zero;exact M).
   exact (proj1 (proj1 (Hok 0%nat 0%nat (x 0%nat) ltac:(lia) (Nat.le_0_l _) (Nat.le_0_l _) M'))).
Qed.
Theorem tv_rect d W x U K l P g m M1 P' g' M :
 rowRect d W x U K -> P=dP d -> (forall v,(v<m)%nat -> g v=rowIn d (x 0%nat) v) -> (thirdDate M1<=m)%nat ->
 (8+4*M1<=U)%nat -> (4+2*M1<=K)%nat ->
 towerV l (Pnx (dP d)) (childClock d (x 0%nat)) M1 P' g' M -> towerV ((d,x 0%nat)::l) P g m P' g' M.
Proof.
 intros R EP Eg HM HU HK T.
 apply (lin3i36_visit.tv_cons d (x 0%nat) l P g m M1 P' g' M EP Eg (proj1 (proj2 R)) HM);[|exact T].
 intros j Hj. apply (lin3x34_c_h50_bridge.rect_paid d W x U K R j);clear - Hj HU HK;lia.
Qed.
