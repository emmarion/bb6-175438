From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e41_tow lin3e584_row lin3e626_kind lin3e637_depth lin3e640_stop lin3e781_fields lin3i14_e626_kind.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e20_zone lin3e41_tow lin3e584_row lin3b2_rle lin3e637_depth lin3e640_stop.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque profile lin3e584_plan.amount lin3e634_seed.next_input finalPrice deepState.
From L3 Require Import lin3e584_row lin3e781_fields lin3e626_kind lin3i14_e626_kind lin3b2_rle.
Local Open Scope nat_scope.
Definition earlySaved k z a w R :=
 let d:=profile k (S z+a) in let r:=finalPrice (profile k) (S z) (prior k z) a in
 let q:=S (Pnx (dP d)) in
 exists s p rho v,rho<4 /\ payBand p q v /\
 suffix (nextKind s rho) (nextSize s p q rho)=den R 0inf /\ atTen d r 5 v w.
