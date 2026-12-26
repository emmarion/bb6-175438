(* lin3xs6_z_w10_size: lin3w10_size WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w10_size. *)
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e35_kap lin3e368_origin lin3e41_tow lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h92_meter lin3h94_tail lin3i42_link lin3xs6_z_i42_link lin3i49_form lin3xs6_z_i49_form lin3v05_band lin3v05_front lin3v06_grow lin3v11_tierows lin3xs6_z_v11_tierows lin3v20_lfour lin3w03_size lin3xs6_z_w03_size.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e368_origin lin3e35_kap.
From L3 Require Import lin3e137_cnt.
From L3 Require Import lin3w10_size.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation gfront := lin3i42_link.gfront.
Local Notation qeFour := lin3v20_lfour.qeFour.
Local Notation turnsO n := (lin3h94_tail.turnsLeftO true (S n) (lin3v20_lfour.fourH n)).
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Section Sizes.
Variables (n z:nat).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation T := (dP (profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (turnsO n).
Lemma floor_arith p f v t zz b : t+3<=f*b -> f<=v -> zz+7<=p -> Z.to_nat (13+Z.of_nat zz-536870912)+(t+39+(2*(3+zz)+1))<=8*p+28+v*b+0.
Proof. intros A B C. pose proof (Nat.mul_le_mono_r _ _ b B). lia. Qed.
Theorem four_floor : F<=u -> Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qeFour n.
Proof.
 intro H. destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 rewrite qe_four. pose proof (floor_arith _ _ _ _ _ _ L2 H Hz) as A. revert A.
 generalize (u*(2*P0K k+5)) (lastTurnL k). intros. lia.
Qed.
End Sizes.
Lemma mg_free mg mg' d r u m v f lo hi : lin3xs6_z_f10_guard.rOK mg' -> lin3xs6_z_f10_guard.rOK (mg'+1) ->
 Z.to_nat (mg'-536870912)+(Pnx (dP d)+39)<=lo -> lin3xs6_z_i42_link.rowGuardG mg d r u m v f lo hi -> lin3xs6_z_i42_link.rowGuardG mg' d r u m v f lo hi.
Proof. unfold lin3xs6_z_i42_link.rowGuardG. cbv zeta. intros A B S (_ & _ & C1 & C2 & C3 & C4 & C5 & C6 & C7 & _ & C9). exact (conj A (conj B (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj S C9)))))))))). Qed.
