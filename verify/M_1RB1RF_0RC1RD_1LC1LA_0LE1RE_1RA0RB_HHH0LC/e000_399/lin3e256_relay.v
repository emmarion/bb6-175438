From L3 Require lin3e221_loop lin3e223_place lin3e224_cross lin3e229_facts lin3e229_test lin3e230_cost lin3e230_fire lin3e236_deposit lin3e236_measure lin3e255_tick lin3e256_join lin3e256_price lin3e256_upper lin3e34_tr lin3e38_fin lin3e38_up lin3e41_fin lin3e9_unit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_cross lin3e230_fire lin3e236_measure lin3e236_deposit lin3e41_fin lin3e38_fin.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e223_place lin3e221_loop lin3e229_facts lin3e38_up lin3e229_test lin3e230_cost lin3e256_price lin3e256_join lin3e256_upper.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque tick capS lin3e39_inst.lamT lin3e39_inst.kapT lin3e20_zone.Pnx lin3e35_kap.PK KR B0of carry_on price_call.
Definition resetAt ka d st a : lst :=
 (removelast (newLv (KR (upperP ka)) d (rsOf st)),(a-2)%N,None,None).
Lemma cost_tick n w d z g gf rho m s inc r st st' :
 let ka:=level n in let P:=upperP ka in let a:=deposit s m inc in
 z=(rsOf z,bigSix ka,Some g,Some gf) ->
 fits ka d z -> passesU ka w d z ->
 (0<=thirdGap P gf)%Z ->
 measured ka (highLast ka d z) g rho m s inc ->
 (Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf (third ka) s)=r)%Z ->
 tick [d3K ka 0 0 0] r [st] [st'] ->
 tick (specs ka w) d [z;st] [resetAt ka d z a;st'].
Proof.
 intros ka P a E F W H M D U.
 pose proof (deposit_room n _ _ _ _ _ _ (proj1 M)) as T.
 assert (B:(B0of P (M2K ka)<=Z.of_N (a-2))%Z).
 { unfold passesU in W. rewrite E in W,T. exact (proj2 (proj2 (T (proj1 (proj2 W))))). }
 rewrite E in F,W,M |- *.
 pose proof (paid_call ka w d (rsOf z) g gf rho m s inc F W H M) as C.
 rewrite Z2N.id in D by exact H. fold P in C. rewrite D in C.
 exact (carry_tick (root ka (ka+5) (ka+6) w) (d3K ka 0 0 0) [] d (rsOf z) (bigSix ka)
   g gf _ a r st [] [st'] C U B).
Qed.
