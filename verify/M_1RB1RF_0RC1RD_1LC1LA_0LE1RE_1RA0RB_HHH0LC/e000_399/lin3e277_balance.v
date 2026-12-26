From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e237_value lin3e257_div lin3e257_gate lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e16_turn lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e276_enter lin3e258_forecast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma measured_bill P x g s m :
 measured_child P x g s m ->
 Z.of_N (bOf (S (Pnx P)) s)=bill P x g/15.
Proof.
 intros (H & E & _).
 rewrite (bOf_psi _ _ H).
 pose proof (proj2 (exact_fees P x g)) as T.
 unfold bill,phi3,final3 in T |- *.
 assert (Q:odd3 P=S (Pnx P)) by (unfold Pnx,odd3,pc3;lia).
 rewrite Q in T |- *. lia.
Qed.
Local Opaque outR bill thirdGap KR.
Lemma child_arrival d r j G g gf u m :
 let P:=dP d in let q:=S (Pnx P) in
 0<=thirdGap P gf ->
 measured_child P (outR d r j) g u m ->
 (u<=2*LpN q)%N /\
 Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf q u)=
    forecast d r (j,G,Some g,Some gf).
Proof.
 intros P q L H. split;[exact (proj1 H)|].
 unfold q. rewrite Z2N.id by exact L. rewrite (measured_bill _ _ _ _ _ H).
 reflexivity.
Qed.
