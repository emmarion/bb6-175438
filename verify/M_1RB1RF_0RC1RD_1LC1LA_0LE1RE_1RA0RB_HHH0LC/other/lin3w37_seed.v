From L3 Require lin3e257_measured lin3e35_kap lin3e504_hist lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_prefix lin3e664_solid lin3e669_origin lin3e671_law lin3e675_zero lin3e696_law lin3e696_room lin3e699_bound lin3e699_guard lin3e716_iter lin3e716_turn lin3e718_law lin3e719_rewind lin3e787_seed lin3f18_sweep lin3x04_seed.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e35_kap lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e716_turn lin3e716_iter lin3e257_measured lin3e504_hist lin3e669_origin lin3e696_law lin3e719_rewind lin3e787_seed lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker lastTurn.
From L3 Require Import lin3f18_sweep.
Theorem seed_sweep_next k U u m base :
 let q:=lastTurn k in let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r q in
 7<=k -> 0<wideMarker d r (S q) -> rootCase k (rootDate k) -> seedGap k ->
 seedAt k U=(u,m,base) ->
 rootDate k<=u /\ u<q /\ m<=P0K k /\ 0<h /\ sweepable k u m (S (S q-u)) /\
 (lin3e664_solid.intact d r (S q) h /\ permit d r (S q) /\ h<=S q /\ lin3e675_zero.fitsRow d r (S q) h /\ forced d r (S q) /\ digitOK d r (S q)).
Proof.
 intros q d r h0 K Ln Choice Gap Seed. set (C:=rootDate k).
 pose proof (seed_cases k U u m base Choice Seed) as Case.
 destruct (seed_keep k u m K Case) as [Range Ready]. fold C d r in Range,Ready.
 pose proof (root_date k K) as F. fold C in F.
 pose proof (room_past k C K F) as Rm. pose proof (proj1 (turn_spec k K)) as Ts. fold q in Ts.
 destruct (bottom_ready k K) as [V A]. fold d r in V.
 assert (Lt:u<q) by lia.
 assert (Step:forall a,wideMarker d r (S (u+a))+17<=wideMarker d r (u+a) \/ wideMarker d r (S (u+a))=0).
 { intro a. destruct (Ready a) as (_ & _ & Fo & _).
   pose proof (proj2 (next_bar d r (u+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
   change (retreat 0) with 17 in Dn. lia. }
 assert (Lm:0<h0).
 { destruct (Step (q-u)) as [X|X];replace (u+(q-u)) with q in X by lia;unfold h0;lia. }
 destruct (lin3x04_seed.seed_sweep_pos k U u m base K Lm Choice Gap Seed) as (R1 & _ & Mb & Sw). fold q in Sw.
 split;[exact R1|]. split;[exact Lt|]. split;[exact Mb|]. split;[exact Lm|].
 replace (S q-u) with (S (q-u)) by lia.
 pose proof (Ready (S (q-u))) as Kp. cbn [savedCount] in Kp.
 replace (u+S (q-u)) with (S q) in Kp by lia. replace (u+(q-u)) with q in Kp by lia. fold h0 in Kp.
 split.
 - intros a J. destruct (Nat.eq_dec a (S (q-u))) as [E|E];[|exact (Sw a ltac:(lia))].
   subst a. cbv zeta. fold d r. cbn [savedCount].
   replace (u+S (q-u)) with (S q) by lia. replace (u+(q-u)) with q by lia. fold h0.
   split;[exact Ln|]. split;[|split;[exact Kp|exact (previous_valid k q K)]].
   destruct (Step (q-u)) as [X|X];replace (u+(q-u)) with q in X by lia;fold h0 in X;lia.
 - destruct Kp as (M & Fit & Fo & Di & Pe).
   split;[exact (proj1 (proj2 (usable d r q V)))|]. exact (conj Pe (conj M (conj Fit (conj Fo Di)))).
Qed.
