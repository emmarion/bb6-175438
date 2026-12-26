From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e41_tow lin3e584_row lin3e671_law lin3e699_guard lin3f27_fold lin3i48_shape.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow.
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
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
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
From L3 Require Import lin3e137_cnt.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Definition coarseW n z : Prop :=
 let k:=level n in let m:=S n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 3*C+k+30<=10*4^(5+z) /\ 2*4^(5+z)<=C /\ C<=q /\ 2*(18+4*q)+12<=cntA m false /\
 lin3f27_fold.rowsGrow (lin3i48_shape.rootRow k::lin3i48_shape.rowsOf k z)<=(S (S q)-C)*(dP (lowD k 3)+3)+8*T.
Lemma cnt_closed m :
 46*4^(m+2)<=6*cntA m false+3*m+22 /\ 6*cntA m false+3*m+19<=46*4^(m+2).
Proof.
 unfold cntA. destruct (Nat.even m) eqn:E.
 - pose proof (lin3e137_cnt.kL_ev m E) as H. assert (EP:(4^Z.of_nat (m+2))%Z=Z.of_nat (4^(m+2))) by (rewrite Nat2Z.inj_pow;reflexivity). rewrite EP in H. clear EP.
   revert H. generalize (lin3e137_cnt.kL m),(4^(m+2)). intros a b H. lia.
 - pose proof (lin3e137_cnt.kL_od m E) as H. assert (EP:(4^Z.of_nat (m+2))%Z=Z.of_nat (4^(m+2))) by (rewrite Nat2Z.inj_pow;reflexivity). rewrite EP in H. clear EP.
   revert H. generalize (lin3e137_cnt.kL m),(4^(m+2)). intros a b H. lia.
Qed.
Lemma lin_lo (u d X Y F T:nat) :
 2*F+2<=u+4*d -> T+3<=F*X -> Y+1=4*X -> 2*T+6+2*X<=u*X+d*Y+d.
Proof.
 intros A B E. pose proof (Nat.mul_le_mono_r _ _ X A) as M.
 assert (E2:u*X+d*Y+d=(u+4*d)*X) by nia.
 rewrite E2. refine (Nat.le_trans _ _ _ _ M). nia.
Qed.
Lemma lin_hi (u d X Y F T:nat) :
 3*(u+4*d)<=22*F -> F*X<=T+3*F -> Y+1=4*X -> 3*(u*X+d*Y)<=22*T+66*F.
Proof.
 intros A B E. pose proof (Nat.mul_le_mono_r _ _ X A) as M.
 assert (E2:u*X+d*Y+d=(u+4*d)*X) by nia. nia.
Qed.
