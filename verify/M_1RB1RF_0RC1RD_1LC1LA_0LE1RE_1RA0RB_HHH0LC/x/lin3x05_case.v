From L3 Require lin3e223_place lin3e257_measured lin3e41_tow lin3e671_law lin3e772_index lin3e774_residue lin3e786_switch lin3v09_root lin3x05_guard lin3x05_merge lin3x05_site lin3x05_three.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e223_place lin3e257_measured lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3v09_root lin3e772_index.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Transparent upperP.
Definition lowBand k : Prop :=
 rootDate k mod 2=1 /\ (15*chargeAt (dP (lowD k 3)) (contact k)<=112*4^Z.of_nat (dP (lowD k 3)))%Z.
Lemma low_price k : lowBand k -> occupiedPrice k (rootDate k).
Proof. intros [O R]. split;[exact O|]. left. exact R. Qed.
Theorem low_four k : lowBand k -> (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros (_ & R). change (upperP k) with (dP (lowD k 3)). unfold chargeAt in R.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem middle_four k : 7<=k -> lin3e774_residue.middle (dP (lowD k 3)) (contact k) -> (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K [_ H]. change (upperP k) with (dP (lowD k 3)). unfold chargeAt,lin3e774_residue.scale in H.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem case_one k : 7<=k -> rootDate k mod 4=1 -> lowBand k ->
 lin3x05_site.occCase k /\ (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof. intros K M P. split;[left;exact (conj M (low_price k P))|exact (low_four k P)]. Qed.
Theorem case_three_low k : 7<=k -> rootDate k mod 4=3 -> lowBand k -> lin3e786_switch.secondToll k=true ->
 lin3x05_site.occCase k /\ (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K M P T. pose proof (low_four k P) as F. split;[right|exact F].
 split;[exact M|]. split;[exact (lin3x05_three.inside_price k _ K (lin3e671_law.root_date k K) (low_price k P))|]. exact (conj F T).
Qed.
Theorem case_three_middle k : 7<=k -> rootDate k mod 4=3 -> lin3e774_residue.middle (dP (lowD k 3)) (contact k) ->
 lin3e786_switch.secondToll k=true -> lin3x05_site.occCase k /\ (contact k<=4*4^Z.of_nat (upperP k))%Z.
Proof.
 intros K M P T. pose proof (middle_four k K P) as F. split;[right|exact F].
 assert (O:rootDate k mod 2=1).
 { pose proof (Nat.div_mod_eq (rootDate k) 4). pose proof (Nat.div_mod_eq (rootDate k) 2). pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia)). lia. }
 split;[exact M|]. split;[exact (lin3x05_merge.middle_root k K O P)|]. exact (conj F T).
Qed.
