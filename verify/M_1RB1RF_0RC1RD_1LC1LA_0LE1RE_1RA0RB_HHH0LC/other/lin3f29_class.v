From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e584_plan lin3e584_row lin3e626_kind lin3e628_ratio lin3f29_edge lin3f29_tail.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow.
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
From L3 Require Import lin3b2_rle lin3e20_zone.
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
From L3 Require Import lin3e584_plan lin3e584_row lin3e628_ratio lin3f29_edge lin3f29_tail.
Local Open Scope nat_scope.
Definition tailSet (t:bool) u r k z (kind:suffixKind) N :=
 let q:=S (Pnx (dP (profile k (S z+(k-7-z))))) in
 exists s p rho,rho<4 /\ stableSize s p q /\
  fromStart (profile k) (S z) (k-7-z) (nextKind (Swept t) r) (nextSize (Swept t) u (altitude k (S z)) r) s p /\
  kind=nextKind s rho /\ N=nextSize s p q rho.
Lemma tail_in_set t u r k z R : stableTail t u r k z R ->
 exists kind N,tailSet t u r k z kind N /\ lin3e626_kind.suffix kind N=den R 0inf.
Proof.
 intros (s & p & rho & L & (St & Fr) & E).
 exists (nextKind s rho),(nextSize s p (S (Pnx (dP (profile k (S z+(k-7-z)))))) rho).
 split;[|exact E]. exists s,p,rho. exact (conj L (conj St (conj Fr (conj eq_refl eq_refl)))).
Qed.
