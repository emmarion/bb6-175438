From L3 Require lin3e626_kind lin3f27_link lin3f29_class lin3f30_ten lin3f44_endv.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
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
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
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
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e626_kind lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3f29_class lin3f30_ten.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3f30_ten lin3f44_endv.
Local Open Scope nat_scope.
Definition farKindsD (t:bool) u r k z fr10 :=
 forall kind N,tailSet t u r k z kind N -> farOKd kind (looseK (fK fr10)).
Lemma next_not_swept s rho o : nextKind s rho<>Swept o.
Proof.
 destruct s as [one| | |];cbn [nextKind].
 - destruct (Nat.eqb rho (if one then 0 else 1));[discriminate|]. destruct one;discriminate.
 - discriminate.
 - destruct (Nat.even rho);discriminate.
 - destruct (Nat.even rho);discriminate.
Qed.
Theorem far_kinds_d t u r k z : farKindsD t u r k z F1.
Proof.
 intros kind N (s & p & rho & _ & _ & _ & E & _). cbn [fK looseK].
 pose proof (next_not_swept s rho) as NS. rewrite <-E in NS.
 destruct kind as [o| | |];cbn [farOKd];[exact (NS o eq_refl)|discriminate|reflexivity|reflexivity].
Qed.
