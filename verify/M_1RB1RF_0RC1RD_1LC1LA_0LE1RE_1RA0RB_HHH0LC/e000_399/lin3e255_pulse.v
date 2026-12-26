From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e255_clock lin3e38_up lin3e8_arith.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Pulse ds ss ss' :=
 exists X r Y, upT closedTop ds X r ss []=Some (Y,ss',[]).
Definition local_change s t s' t' ds :=
 (digit s'= (S (digit s)) mod 4) /\
 length (rsOf s')=length (rsOf s)+(if Nat.even (digit s) then 1 else 0) /\
 (if Nat.eqb (digit s) 3 then Pulse ds t t' else t'=t).
Lemma car_length (l m:list Z) (x y z w:Z) :
 Some (l,x,y)=Some (m,z,w) -> m=l.
Proof. congruence. Qed.
Lemma pulse_head d ds s t out :
 Pulse (d::ds) (s::t) out ->
 exists s' t', out=s'::t' /\ local_change s t s' t' ds.
Proof.
 intros (X & r & Y & E). destruct s as [[[rs G] [a|]] [b|]];cbn [upT] in E;
   unfold upSd,upSP,upSF in E;cbv zeta in E.
 - match type of E with context [match ?car with Some _ => _ | None => _ end] =>
     let ty:=type of car in unify ty (option (list Z * Z * Z));
     destruct car as [[[rs1 x] r1]|] eqn:C end;[|discriminate].
   destruct (upT closedTop ds x r1 t []) as [[[u t'] zz]|] eqn:F;[|discriminate].
   destruct (_ && _)%bool;inversion E;subst.
   eexists. eexists. split;[reflexivity|]. split;[reflexivity|]. split.
   + change (length rs1=length rs+0). unfold carF in C. cbv zeta in C.
     match type of C with (if ?b then _ else _) = _ => destruct b in C end;[|discriminate].
     rewrite (car_length _ _ _ _ _ _ C). clear.
     unfold newLv. rewrite removelast_length,trR_length,map_length. lia.
   + exists x,r1,u. exact F.
 - destruct (capSb _ _ _ _ _);inversion E;subst.
   eexists. eexists. split;[reflexivity|]. split;[reflexivity|]. split;[|reflexivity].
   unfold mgF,newLv. cbn [rsOf fst digit Nat.even].
   rewrite removelast_length,trR_length,map_length. lia.
 - destruct (capSb _ _ _ _ _);inversion E;subst.
   eexists. eexists. split;[reflexivity|]. split;[reflexivity|]. split;[|reflexivity].
   unfold plF,newLv. cbn [rsOf fst digit Nat.even]. rewrite trR_length,map_length. lia.
 - destruct (capSb _ _ _ _ _);inversion E;subst.
   eexists. eexists. split;[reflexivity|]. split;[reflexivity|]. split;[|reflexivity].
   unfold plF,newLv. cbn [rsOf fst digit Nat.even]. rewrite trR_length,map_length. lia.
Qed.
