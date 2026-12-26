From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e213_train lin3e375_entry lin3e375_size lin3e93_sweep lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3r_rules lin3e375_entry lin3e375_size lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition available n (rear:nat->list run->Prop) :=
 let z:=middleSize n in
 exists l v Rt rs dst,
 (p4 z<=Z.of_nat v<=120*p4 z)%Z /\ rear v Rt /\ length rs=2 /\
 c0 -[tm]->+ dst /\ freshState n l Rt rs v dst.
Lemma even_cap z v : (p4 (S z)<=Z.of_nat v<=120*p4 z)%Z ->
 (p4 z<=Z.of_nat v<=120*p4 z)%Z.
Proof. rewrite fourS. pose proof (four_pos z). lia. Qed.
Local Opaque lin3e366_join.depthD lin3e93_sweep.p4 lin3e137_cnt.cntA lin3e35_kap.P0K lin3e35_kap.PK lin3e223_place.upperP lin3e234_scale.even3.
