From L3 Require lin3e20_zone lin3e227_upper lin3e27_geo lin3e316_wide lin3e318_three lin3e39_inst lin3e41_tow lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_age lin3e579_class lin3e579_speed lin3e663_drift lin3e664_prefix lin3e665_align lin3e675_zero lin3e695_drop lin3e695_edge lin3e695_turn lin3h32_line lin3h42_rect lin3h50_bridge lin3i36_visit.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation viable := lin3e664_prefix.viable.
Local Notation durable := lin3e665_align.durable.
Local Notation markedFrom := lin3e695_turn.markedFrom.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation forced := lin3e663_drift.forced.
Local Notation fitsRow := lin3e675_zero.fitsRow.
Local Notation turnWindow := lin3e675_zero.turnWindow.
Local Notation rapid := lin3e318_three.rapid.
Local Notation compatible := lin3e579_class.compatible.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation towerV := lin3i36_visit.towerV.
Theorem rect_viable e W x U K : rowRect e W x U K -> viable e (x 0%nat).
Proof.
 intro R. pose proof R as (D & RA & _ & Hl & HW & Hin & Hok & _).
 split;[exact D|]. split;[exact (proj1 RA)|]. split.
 - unfold lin3e573_order.capital. rewrite (lin3h50_bridge.base_mass e W x U K R). exact HW.
 - pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
   assert (M':lin3h32_line.massG e W (lin3h32_line.cfL (dlam e) 0 0) (x 0%nat)) by (rewrite lin3h32_line.cf_zero;exact M).
   exact (proj1 (proj1 (Hok 0%nat 0%nat (x 0%nat) (le_n _) (Nat.le_0_l _) (Nat.le_0_l _) M'))).
Qed.
Theorem durable_marked d r u : LvD d -> lin3e316_wide.wide d -> markedFrom d r u -> durable d r u.
Proof.
 intros D Wd M v i Hv Hi B. destruct (lin3e316_wide.wide_properties d D Wd) as (_ & L & _).
 exact (L _ (M v i Hv Hi) B).
Qed.
Theorem marked_age d r u i : LvD d -> compatible d -> dlam d=lamT i ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat -> markedFrom d r u.
Proof.
 intros D C L A. apply (lin3e695_turn.marked_later d r u D).
 - destruct C as (_ & _ & C). unfold lin3e573_order.capital,lin3e27_geo.vL in C. rewrite Z.add_comm. exact C.
 - apply (proj2 (lin3e579_age.youngest d r u D C)). unfold lin3e579_age.enoughAge. rewrite L.
   exact (lin3e579_speed.scale_age i (u-u/2) (dh d) (lin3e573_order.capital d r) A).
Qed.
Theorem turn_atoms d r u i : viable d r -> rapid d -> dlam d=lamT i -> linedUp d -> markedFrom d r u ->
 (tollL (dP d)<=rowPrice d r u)%Z ->
 fitsRow d r u (u/2) /\ forced d r u /\ durable d r u /\ forall m, turnWindow d r i u m.
Proof.
 intros V Ra L Li M T.
 pose proof (proj2 (lin3e695_edge.first_iff d r u V Ra) T) as F.
 pose proof (lin3e695_edge.forced_fit d r u Ra F) as Fo.
 split;[exact F|]. split;[exact Fo|]. split;[exact (durable_marked d r u (proj1 V) (proj1 Li) M)|].
 intros m v [H _] _. exact (lin3e695_turn.automatic_turns d r i u V L Li M Fo v H).
Qed.
Theorem tv_rect d W x U K l P g m M1 P' g' M :
 rowRect d W x U K -> P=dP d -> (forall v,(v<m)%nat -> g v=rowIn d (x 0%nat) v) -> (thirdDate M1<=m)%nat ->
 (8+4*M1<=U)%nat -> (4+2*M1<=K)%nat ->
 towerV l (Pnx (dP d)) (childClock d (x 0%nat)) M1 P' g' M -> towerV ((d,x 0%nat)::l) P g m P' g' M.
Proof.
 intros R EP Eg HM HU HK T.
 apply (lin3i36_visit.tv_cons d (x 0%nat) l P g m M1 P' g' M EP Eg (proj1 (proj2 R)) HM);[|exact T].
 intros j Hj. apply (lin3h50_bridge.rect_paid d W x U K R j);clear - Hj HU HK;lia.
Qed.
