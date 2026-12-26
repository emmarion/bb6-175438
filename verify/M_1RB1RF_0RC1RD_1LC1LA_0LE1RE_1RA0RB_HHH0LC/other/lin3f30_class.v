From L3 Require lin3e20_zone lin3e233_train lin3e292_choose lin3e292_end lin3e366_train lin3e41_tow lin3e584_row lin3e626_kind lin3f29_class.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e626_kind.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e584_row lin3f29_class.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
Lemma tail_bound t u r k z kind N :
 let q:=S (Pnx (dP (profile k (S z+(k-7-z))))) in
 tailSet t u r k z kind N -> q+21<=N /\ N+3<=2*q.
Proof.
 intros q (s & p & rho & L & (S0 & A & B & _) & Dv & -> & ->). fold q.
 unfold nextKind,nextSize,lin3e366_train.sizeD,lin3e233_train.z3,
   lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent.
 destruct s as [one| | |];[contradiction| | |];destruct (Nat.even rho);cbn [negb];lia.
Qed.
