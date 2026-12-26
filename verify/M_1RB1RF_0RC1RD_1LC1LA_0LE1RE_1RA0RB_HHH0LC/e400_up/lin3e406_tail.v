From BusyCoq Require Individual62 TM.
From L3 Require lin3e329_single lin3e358_cover lin3e404_tail lin3e91_sweep lin3e93_sweep lin3e96_ind.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque lin3e259_block.currentR lin3e137_cnt.cntA lin3e257_gate.outR.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e329_single lin3e96_ind lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt Lres.
Local Opaque nnL lin3e94_trunc.TrS.
From L3 Require Import lin3e96_ind lin3e358_cover lin3e91_sweep lin3e404_tail lin3e93_sweep.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition tagged_sweep :=
 exists c total, c0 -[L3]->+ swCfg 2 (SwO (N.to_nat 16411559) 1 c) /\
 swForm (SwO (N.to_nat 16411559) 1 c) /\
 (level_price-9*Z.of_N 16411559-5<=Z.of_N (aO 1 c)<=p4 (N.to_nat 16411559+9))%Z /\
 (total mod 4=3)%Z /\ Z.of_N (aO 1 c)=sweep_value 2 actualFb (N.to_nat 16411559) total.
