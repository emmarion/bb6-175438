From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition digit (s:lst) := match s with
 | (_,_,None,None)=>0 | (_,_,Some _,None)=>1
 | (_,_,None,Some _)=>2 | (_,_,Some _,Some _)=>3 end.
Fixpoint phase (ss:list lst) := match ss with
 | []=>0 | s::t=>digit s+4*phase t end.
Lemma digit_lt s : digit s < 4.
Proof. destruct s as [[[rs G] [a|]] [b|]];cbn [digit];lia. Qed.
Definition closedTop (_ _:Z) (_:list lev) : option (N*list lev) := None.
Lemma tick_phase ds :
 forall X r ss z Y ss' z',
 upT closedTop ds X r ss z=Some (Y,ss',z') ->
 phase ss'=S (phase ss) /\ z'=z /\ ss'<>[].
Proof.
 induction ds as [|d ds IH];intros X r ss z Y ss' z' E.
 - destruct ss;discriminate.
 - destruct ss as [|[[[rs G] [a|]] [b|]] t].
   + destruct z;[|discriminate]. cbn [upT] in E.
     unfold topP,topF in E. destruct (_ && _)%bool;inversion E;subst.
     split;[reflexivity|]. split;[reflexivity|discriminate].
   + cbn [upT] in E. unfold upSd,upSP,upSF in E. cbv zeta in E.
     match type of E with context [match ?car with Some _ => _ | None => _ end] =>
       let ty:=type of car in unify ty (option (list Z * Z * Z)); destruct car as [[[rs1 x] r1]|] eqn:C end;[|discriminate].
     destruct (upT closedTop ds x r1 t z) as [[[u t'] zz]|] eqn:F;[|discriminate].
     destruct (_ && _)%bool;inversion E;subst.
     destruct (IH _ _ _ _ _ _ _ F) as (H & J & _).
     split;[cbn [phase digit];lia|]. split;[exact J|discriminate].
   + cbn [upT] in E. unfold upSd,upSP,upSF in E.
     destruct (capSb _ _ _ _ _);inversion E;subst.
     split;[reflexivity|]. split;[reflexivity|discriminate].
   + cbn [upT] in E. unfold upSd,upSP,upSF in E.
     destruct (capSb _ _ _ _ _);inversion E;subst.
     split;[reflexivity|]. split;[reflexivity|discriminate].
   + cbn [upT] in E. unfold upSd,upSP,upSF in E.
     destruct (capSb _ _ _ _ _);inversion E;subst.
     split;[reflexivity|]. split;[reflexivity|discriminate].
Qed.
