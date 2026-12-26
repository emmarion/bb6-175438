From L3 Require lin3e20_zone lin3e221_loop lin3e257_measured lin3e35_kap lin3e41_tow lin3e584_row lin3e671_law lin3e699_guard lin3e714_train lin3f27_fold lin3i48_shape lin3v05_band lin3v05_end.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e35_kap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Theorem limit_top k z : k=z+7 -> 48*dP (profile k (S z))<=lin3e714_train.limit (Pnx (PK k)).
Proof.
 intro K. destruct (lin3v05_band.top_facts k z K) as (HF & _ & _ & L2 & _). cbv zeta in HF,L2.
 assert (A:4^(5+z)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (lin3v05_end.limit_lin (Pnx (PK k)) (4^(5+z)) A) as L.
 assert (B:3*(2*P0K k+5)<=Pnx (PK k)) by (unfold Pnx,PK;lia).
 pose proof (Nat.mul_le_mono_l _ _ (4^(5+z)) B) as M.
 rewrite Nat.mul_assoc,(Nat.mul_comm (4^(5+z)) 3),<-Nat.mul_assoc in M.
 revert L2 L M. generalize (lin3e714_train.limit (Pnx (PK k))),(4^(5+z)*Pnx (PK k)),(4^(5+z)*(2*P0K k+5)),
  (dP (profile k (S z))). intros. lia.
Qed.
Definition rootBand n z : Prop :=
 let k:=level n in 3*rootDate k+k+30<=10*4^(5+z) /\ 2*4^(5+z)<=rootDate k.
Definition growCap n z : Prop :=
 let k:=level n in
 lin3f27_fold.rowsGrow (lin3i48_shape.rootRow k::lin3i48_shape.rowsOf k z)<=
  (S (S (lastTurn k))-rootDate k)*(dP (lowD k 3)+3)+8*dP (profile k (S z)).
Lemma odd_two n : (n+4) mod 4=2 -> Nat.odd (S n)=true.
Proof.
 intro H. pose proof (Nat.div_mod_eq (n+4) 4) as E. rewrite H in E.
 apply Nat.odd_spec. exists (2*((n+4)/4)-1). revert E. generalize ((n+4)/4). intros a E. lia.
Qed.
