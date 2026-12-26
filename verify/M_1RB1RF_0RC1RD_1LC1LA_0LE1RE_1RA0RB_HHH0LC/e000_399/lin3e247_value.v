From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e38_lvk lin3e233_mark lin3e233_train lin3e233_end lin3e233_middle.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e82_tok lin3e213_contact lin3e247_paid lin3e82_word lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition debt5 q p I b := (signal5 q p I b-base (size5 q p))%Z.
Lemma data5 q p I b W G u :
 let f:=size5 q p in let V:=signal5 q p I b in let x:=N.to_nat G+(b-paid4 p) in
 scales3 q p -> lin3e233_middle.middle q I ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 Rep (lin3e233_end.after3 q p I (paid4 p)) W G ->
 data KE [] f (value f (debt5 q p I b)) (full KE [] W u x) W u x /\
 (0<debt5 q p I b)%Z.
Proof.
 intros f V x A M (H & J) (X & L & _ & E).
 pose proof (signal_band q p I b A M J) as (D & B).
 pose proof (proj1 (end3_price _ _ A)) as T.
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paid4 p)+Z.of_N G)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=3+z) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin f ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (paid4_eq p) as U. pose proof (base_range f) as C.
 assert (Z0:(0<=mdZ (Z.of_nat z))%Z) by (unfold mdZ;nia).
 assert (Y:(Ew W-Z.of_nat x=V)%Z) by (unfold x,V,signal5;fold z;lia).
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,x in *;lia|]. split;[|reflexivity].
   unfold value,debt5. fold f V. lia.
 - unfold debt5. fold f V. lia.
Qed.
Theorem contact5 q p I b W G u l r :
 let f:=size5 q p in let D:=debt5 q p I b in
 let B:=full KE [] W u (N.to_nat G+(b-paid4 p)) in
 scales3 q p -> lin3e233_middle.middle q I ->
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 Rep (lin3e233_end.after3 q p I (paid4 p)) W G ->
 ready f D B /\
 cfgS (lin3e233_end.after3 q p I (paid4 p)) W l u
   ([S0]^^(N.to_nat G) *> rest5 p b r) -[tm]->* point f D B l r.
Proof.
 intros f D B A M H R.
 destruct (data5 q p I b W G u A M H R) as (X & T).
 unfold rest5. rewrite <-zsplit. exact (canonical f D B W u _ l r T X).
Qed.
