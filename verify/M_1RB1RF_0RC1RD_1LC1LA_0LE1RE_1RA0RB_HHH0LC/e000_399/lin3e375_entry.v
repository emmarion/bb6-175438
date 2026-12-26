From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e221_loop lin3e369_depth lin3e368_opening lin3e374_dates lin3e236_fresh.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition freshState n l Rt rs v dst :=
 let ka:=level n in let irr:=branch n in
 TowerBoth n irr (pairsB irr 2 4) (indexB irr 2 4) (waitB irr 2 4) l Rt
    [root ka 0 0 0] [freshL rs v] dst.
