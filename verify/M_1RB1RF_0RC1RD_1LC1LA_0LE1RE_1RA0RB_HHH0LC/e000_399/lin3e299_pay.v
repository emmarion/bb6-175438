From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e258_forecast lin3e261_pay lin3e273_local lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e299_loose lin3e299_action lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint full_payment ds ss r P u {struct ds} : Prop :=
 match ds,ss with
 | d::tail,((_,_,Some _,Some _) as s)::t =>
   let v:=brief s in let a:=forecast d r v in
   payable d r v /\
   match tail,t with
   | [],[]=>P=Pnx (dP d) /\ u=a
   | _::_,_::_=>full_payment tail t a P u
   | _,_=>False
   end
 | _,_=>False
 end.
Fixpoint reset_rows ds ss r {struct ds} : list lst :=
 match ds,ss with
 | d::tail,s::t =>
    let v:=brief s in
    retained d r (rsOf s) v::reset_rows tail t (forecast d r v)
 | _,_=>[]
 end.
Local Opaque forecast payable retained.
Theorem full_action d ds s t r P u :
 let out:=reset_rows (d::ds) (s::t) r in
 RegA P -> (8*p4 (S P)<u<200*p4 (P+P))%Z ->
 full_payment (d::ds) (s::t) r P u ->
 P=ptop (dP d) (d::ds) /\ length out=length (d::ds) /\
 leaves d ds r s t out [loose P u].
Proof.
 revert d s t r. induction ds as [|e ds IH];intros d [[[rs G] [g|]] [gf|]] t r out R B H;
    try solve [contradiction].
 - destruct t;[|exact (False_rect _ (proj2 H))].
   destruct H as [Y [J K]]. subst P u. split;[reflexivity|]. split;[reflexivity|].
   exact (untracked_place d r rs G g gf R B Y).
 - destruct t as [|a b];[exact (False_rect _ (proj2 H))|].
   destruct H as [Y H].
   destruct (IH e a b _ R B H) as (A & L & U).
   split;[exact A|]. split;[exact (f_equal S L)|].
   exact (lift_suffix _ d e ds r rs G g gf a b _ Y U).
Qed.
