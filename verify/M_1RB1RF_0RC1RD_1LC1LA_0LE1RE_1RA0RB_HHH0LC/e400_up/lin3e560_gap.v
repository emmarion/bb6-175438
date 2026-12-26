From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e229_hit lin3e230_cost lin3e274_return lin3e288_reserve lin3e297_interval lin3e297_saved lin3e297_threshold lin3e299_loose lin3e42_fast lin3e508_dist lin3e521_scale lin3e525_tick lin3e534_rise lin3e536_flow lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e230_cost lin3e288_reserve lin3e42_fast lin3e525_tick lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e257_gate.outR.
From L3 Require Import lin3e299_loose lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e508_dist lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e20_zone lin3e274_return lin3e521_scale lin3e508_dist lin3e536_flow lin3e534_rise lin3e297_threshold lin3e297_interval lin3e297_saved lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Definition strongPrice z y := p4 (S z)<=Z.of_nat y<=80*p4 z.
Lemma narrow_return P z y a b x g :
 let C:=Pnx P in let gf:=save P (N.of_nat (y-2)) a b in
 RegA P -> spacing C z -> (S C+2<=z)%nat -> strongPrice z y ->
 0<=a -> 4*a<=4^Z.of_nat P -> 0<=b -> 4*b<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 p4 (S C)<=2*thirdGap P gf /\ narrowSeed C (further P x g gf).
Proof.
 intros C gf R [_ [S0 _]] L [Y B] A U D T H V.
 pose proof (paid_large (S C) z (Z.of_nat y) L Y) as W. rewrite Nat2Z.id in W.
 pose proof (lin3e297_saved.saved_bounds P (N.of_nat (y-2)) a b R A D T) as M.
 fold gf in M. rewrite p4plus in M.
 pose proof (lin3e274_return.next_scale P) as E. fold C in E.
 pose proof (bill_interval _ _ _ R H V) as F. fold C in F.
 pose proof (toll_room C (proj2 (proj2 R))) as J.
 pose proof (proj2 (costs_positive C (proj2 (proj2 R)))) as K.
 pose proof (quad_le _ _ S0) as O. rewrite p4plus in O. change (p4 5) with 1024 in O.
 pose proof (quad_le P z ltac:(unfold C,Pnx in L;lia)) as I.
 rewrite <-p4_eq in U. pose proof (four_pos (S C)). pose proof (four_pos z).
 unfold further,narrowSeed. lia.
Qed.
