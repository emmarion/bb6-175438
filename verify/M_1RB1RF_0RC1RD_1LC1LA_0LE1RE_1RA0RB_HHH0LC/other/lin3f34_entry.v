From L3 Require lin3e20_zone lin3e41_tow lin3e584_row lin3e653_start lin3e767_paid lin3e767_rows lin3e768_choose lin3e769_test lin3e771_rows lin3e772_rows lin3e775_choice lin3e776_step lin3f27_fold lin3f34_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e584_row lin3e653_start lin3e20_zone lin3e768_choose lin3e769_test lin3e775_choice lin3e772_rows lin3e776_step lin3e767_rows lin3e771_rows lin3e767_paid lin3f27_fold lin3f34_rows.
Import ListNotations.
Local Open Scope nat_scope.
Definition rearRows k z : list rowD :=
 let tail:=behindRows k z++shiftRows k z (k-7-z) in
 if lin3e768_choose.extra k then
   if takeShort k then []
   else if needsCarry k then (if bandCheck k then [] else extraRow k::extraFourth k::tail)
   else paidRow k::fourthRow k::tail
 else thirdRow k::fourthRow k::tail.
Definition rearCovered k :=
 lin3e768_choose.extra k=true -> takeShort k=false /\ (needsCarry k=true -> bandCheck k=false).
Definition rearNormal k z :=
 (lin3e768_choose.extra k=false -> rowNormal (thirdRow k)) /\
 (lin3e768_choose.extra k=true -> needsCarry k=false -> horizonY k mod 2=0) /\
 (lin3e768_choose.extra k=true -> needsCarry k=true -> rowNormal (extraFourth k)) /\
 ((lin3e768_choose.extra k=true -> needsCarry k=false) -> rowNormal (fourthRow k)) /\
 List.Forall rowNormal (behindRows k z++shiftRows k z (k-7-z)).
Lemma carry_even k : needsCarry k=true -> horizonY k mod 2=0.
Proof.
 unfold needsCarry. intro E. apply Nat.eqb_eq in E.
 pose proof (Nat.div_mod (horizonY k) 4 ltac:(lia)). pose proof (Nat.div_mod (horizonY k) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (horizonY k) 2 ltac:(lia)). lia.
Qed.
Theorem rear_rows k z w R :
 rearCovered k -> rearNormal k z ->
 shortRows k z w R=rowsRuns (rearRows k z) (runsZ (dP (profile k (S z+(k-7-z)))) w R).
Proof.
 intros C (N3 & Ev & NX & N4 & NT). apply List.Forall_app in NT. destruct NT as [NB NS].
 unfold rearRows. cbv zeta.
 destruct (lin3e768_choose.extra k) eqn:X.
 - destruct (C X) as [TS BC]. unfold shortRows. rewrite TS. unfold mergeRows.
   destruct (needsCarry k) eqn:NC.
   + rewrite (BC eq_refl). unfold tailOf. cbv zeta.
     rewrite (shift_rows _ _ _ _ NS),(behind_rows _ _ _ NB).
     rewrite (extra_third_rows _ _ (carry_even k NC) (NX eq_refl eq_refl)).
     rewrite <-!rowsRuns_app. reflexivity.
   + assert (E:paidThird k (aboveSaved k z (k-7-z) w R)=
       rowsRuns (paidRow k::fourthRow k::behindRows k z++shiftRows k z (k-7-z))
        (runsZ (dP (profile k (S z+(k-7-z)))) w R)).
     { unfold aboveSaved. rewrite (shift_rows _ _ _ _ NS).
       rewrite (above_rows _ _ _ (N4 ltac:(intros _;reflexivity)) NB).
       rewrite (paid_third_rows _ _ (Ev eq_refl eq_refl)).
       rewrite <-!rowsRuns_app. reflexivity. }
     destruct (bandCheck k);[|exact E]. unfold rear. rewrite X,NC. exact E.
 - assert (TS:takeShort k=false) by (unfold takeShort;rewrite X;reflexivity).
   assert (BC:bandCheck k=true) by (unfold bandCheck;cbv zeta;rewrite X;reflexivity).
   unfold shortRows. rewrite TS. unfold mergeRows. rewrite BC. unfold rear. rewrite X.
   unfold aboveSaved. rewrite (shift_rows _ _ _ _ NS).
   rewrite (above_rows _ _ _ (N4 ltac:(intro A;discriminate A)) NB).
   rewrite (third_rows _ _ (N3 eq_refl)).
   rewrite <-!rowsRuns_app. reflexivity.
Qed.
