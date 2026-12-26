From L3 Require lin3e514_deficit lin3e555_age lin3e643_chain lin3e762_edge.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e514_deficit lin3e555_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e643_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e584_plan.altitude lin3e584_row.profile lin3e41_tow.dP lin3e20_zone.Pnx.
From L3 Require Import lin3e762_edge.
Local Open Scope nat_scope.
Local Opaque lin3e636_base.clockState lin3e638_launch.phaseStart lin3e637_depth.deepState lin3e640_stop.atTen lin3e634_seed.next_input lin3e637_depth.finalPrice lin3e570_row.rowIn lin3e626_kind.payBand lin3e626_kind.suffix.
Definition FrameGuard k z a D :=
 length D=S (S (S z)) /\ named D (upstairs k) (ageBase k) /\ priceGuard k D z a.
