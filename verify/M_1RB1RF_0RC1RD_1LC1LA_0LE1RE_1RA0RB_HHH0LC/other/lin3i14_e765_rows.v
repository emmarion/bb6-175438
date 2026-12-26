From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e584_row lin3e626_kind lin3e640_edge lin3e640_stop lin3e762_edge lin3i14_e626_kind.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e20_zone lin3e41_tow lin3e584_row lin3b2_rle lin3e640_stop lin3e640_edge lin3e762_edge.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque profile lin3e584_plan.amount lin3e634_seed.next_input lin3e637_depth.finalPrice lin3e637_depth.deepState.
Local Opaque lin3e550_first.firstPrice lin3e570_row.present lin3e638_launch.phaseStart suffix lin3e636_base.visitDate lin3e570_row.rowIn lin3e636_base.clockState.
Definition preservedZ k z a w R :=
 let d:=profile k (S z+a) in
 let r:=match a with 0=>originR k z | S b=>exitPayAt k z b end in
 let q:=S (Pnx (dP d)) in
 exists s p rho v,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\ atTen d r (lastPhase a) v w.
