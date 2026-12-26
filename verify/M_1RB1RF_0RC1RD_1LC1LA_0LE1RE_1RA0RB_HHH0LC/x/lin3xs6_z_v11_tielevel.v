(* lin3xs6_z_v11_tielevel: lin3v11_tielevel WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v11_tielevel. *)
From L3 Require lin3e20_zone lin3e41_tow lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i42_link lin3xs6_z_i42_link lin3i48_level lin3v11_tierows lin3xs6_z_v11_tierows.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3i48_level.
From L3 Require Import lin3v11_tielevel.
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
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation gfront := lin3i42_link.gfront.
Local Notation rowD := lin3f27_fold.rowD.
Fixpoint okL2 (mg:Z) (P:nat) (f:gfront) (lo HI:nat) (ws:list rowD) (fs:list gfront) : Prop :=
 match ws,fs with
 | [],[] => True
 | (d,r,u,m,v)::ws',f'::fs' => dP d=P /\ lin3xs6_z_v11_tierows.rowGuardG2 mg d r u m v f lo HI /\
     lin3v11_tierows.rowFrontG2 d r u m v f=f' /\ okL2 (mg+1)%Z (Pnx P) f' lo HI ws' fs'
 | _,_ => False
 end.
Lemma guard_weak2 mg d r u m v f lo hi lo' hi' :
 lin3xs6_z_v11_tierows.rowGuardG2 mg d r u m v f lo hi -> lo<=lo' -> hi'<=hi -> lin3xs6_z_v11_tierows.rowGuardG2 mg d r u m v f lo' hi'.
Proof.
 unfold lin3xs6_z_v11_tierows.rowGuardG2. cbv zeta. intros (A & B & C & D & E & F & G & H & I & J & K) L1 L2.
 repeat (split;[assumption|]). split;lia.
Qed.
Lemma okL2_ok ws : forall fs mg P f lo hi HI,
 okL2 mg P f lo HI ws fs -> hi+lin3f27_fold.rowsGrow ws<=HI ->
 lin3xs6_z_v11_tierows.rowsOKG2 mg P f lo hi ws /\ lin3v11_tierows.rowsFrontG2 f ws=List.last fs f.
Proof.
 induction ws as [|[[[[d r] u] m] v] ws IH];intros fs mg P f lo hi HI H Hi.
 - destruct fs;[|destruct H]. split;[exact I|reflexivity].
 - destruct fs as [|f' fs];[destruct H|]. cbn [okL2] in H. destruct H as (EP & G & EF & Rest).
   cbn [lin3f27_fold.rowsGrow] in Hi.
   destruct (IH fs (mg+1)%Z (Pnx P) f' lo (hi+lin3f27_link.rowGrow d r u m) HI Rest ltac:(lia)) as (A & B).
   cbn [lin3xs6_z_v11_tierows.rowsOKG2 lin3v11_tierows.rowsFrontG2]. rewrite EF,last_cons.
   split;[|exact B]. split;[exact EP|]. split;[|exact A].
   apply (guard_weak2 mg d r u m v f lo HI);[exact G|lia|lia].
Qed.
