(* lin3xs6_z_f85_top: lin3f85_top WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f85_top. *)
From BusyCoq Require BB62 Individual62.
From L3 Require lin3e112_cls lin3e112_join lin3e121_ind lin3e17_val lin3e202_path lin3e218_space lin3e25_body lin3e714_reserve lin3xs6_z_e714_reserve lin3e72_ind lin3e91_chain lin3e91_irr lin3e93_sweep lin3e96_ind lin3f07_class lin3f07_parent lin3f10_guard lin3xs6_z_f10_guard.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e91_chain lin3e714_reserve lin3xs6_z_e714_reserve.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e96_ind lin3e91_chain lin3e112_join lin3e112_cls lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e112_cls.
From L3 Require Import lin3e112_cls.
From L3 Require Import lin3f85_top.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Definition endStateM m (Pr:lin3e93_sweep.kd->nat->nat->nat->Prop) (res:nat) (dst:Q*tape) :=
 let u:=lin3e91_chain.Fb1R m in
 exists (G gd len:nat) (st:sst) r X kd hd y b,
  Z.of_nat gd=lin3e91_irr.gDeath (S (S m)) (lin3e72_ind.seqL (S m)) (lin3e96_ind.Fb0of m (lin3e112_join.aEBN m u)) (lin3e17_val.dtsN (S (lin3e112_cls.qE m))) /\
  dst=lin3e96_ind.DthAt (S m) (Z.to_N (lin3e91_irr.Fb1I (S (S m)) (lin3e72_ind.seqL (S m)) (lin3e96_ind.Fb0of m (lin3e112_join.aEBN m u)) (lin3e17_val.dtsN (S (lin3e112_cls.qE m))))) true gd
    (lin3e202_path.at_B m G (lin3f07_parent.endTail st)) /\
  lin3e25_body.Fin (lin3f07_parent.endTail st) /\ lin3e218_space.ample res G /\
  G=Z.to_nat (lin3f07_class.ggR m u len st-lin3e121_ind.costL m u) /\
  rOK r /\ (0<=X)%Z /\ lin3xs6_z_e714_reserve.margin r X kd hd y b st /\ Pr kd hd y len.
