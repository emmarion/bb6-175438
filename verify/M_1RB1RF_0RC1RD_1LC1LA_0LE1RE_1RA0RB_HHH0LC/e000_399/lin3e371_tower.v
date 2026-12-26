From L3 Require lin3e203_ret lin3e209_supply lin3e20_zone lin3e223_place lin3e224_cross lin3e359_end lin3e35_kap lin3e366_join lin3e371_drain lin3e371_end.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e224_cross lin3e203_ret lin3e371_end lin3e371_drain lin3e366_join lin3e359_end.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition towerBudget ka d :=
 let z:=depthD ka in
 (power (next_size (P0K ka))+power z+power (throughD ka z)<=d)%Z.
Lemma tower_formula ka : 5*throughD ka (depthD ka)=29*next_size (P0K ka)+45.
Proof.
 pose proof (depth_formula ka). unfold throughD,endHeight,qHigh,upperP,Pnx,PK,next_size,end_size,tsize in *. lia.
Qed.
Local Opaque power lin3e93_sweep.p4 lin3e137_cnt.cntA P0K PK depthD.
