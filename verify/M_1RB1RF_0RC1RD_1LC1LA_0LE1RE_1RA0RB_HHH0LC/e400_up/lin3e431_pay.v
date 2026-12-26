From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e257_budget lin3e258_forecast lin3e261_pay lin3e273_local lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e299_loose lin3e299_action lin3e299_pay lin3e431_row lin3e425_enter lin3e391_narrow lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition final_payment d r v := RegA (dP d) /\ narrow d r v /\ allowed d r v.
Lemma alternative_place d r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 let u:=forecast d r v in let P:=Pnx (dP d) in
 RegA P -> 8*p4 (S P)<u<200*p4 (P+P) -> final_payment d r v ->
 leaves d [] r s [] [retained d r rs v] [loose P u].
Proof.
 intros s v u P R Band (A & N & B) [D _] [H _] F.
 destruct (alternative_row d r rs G g gf [] [loose P u] D H F A N B
   (proj1 (proj2 (untracked _ _ R Band)) (payment d r v))) as (I0 & Hd & Act).
 split;[exact (conj I0 (conj I I))|]. split;[do 2 eexists;exact (conj eq_refl Hd)|exact Act].
Qed.
Local Open Scope nat_scope.
Fixpoint last_payment ds ss r P u {struct ds} : Prop :=
 match ds,ss with
 | d::tail,((_,_,Some _,Some _) as s)::t =>
   let v:=brief s in let a:=forecast d r v in
   (match tail with []=>final_payment d r v | _=>payable d r v end) /\
   match tail,t with
   | [],[]=>P=Pnx (dP d) /\ u=a
   | _::_,_::_=>last_payment tail t a P u
   | _,_=>False
   end
 | _,_=>False
 end.
Local Opaque forecast payable retained.
Theorem last_action d ds s t r P u :
 let out:=reset_rows (d::ds) (s::t) r in
 RegA P -> (8*p4 (S P)<u<200*p4 (P+P))%Z ->
 last_payment (d::ds) (s::t) r P u ->
 P=ptop (dP d) (d::ds) /\ length out=length (d::ds) /\
 leaves d ds r s t out [loose P u].
Proof.
 revert d s t r. induction ds as [|e ds IH];intros d [[[rs G] [g|]] [gf|]] t r out R B H;
    try solve [contradiction].
 - destruct t;[|exact (False_rect _ (proj2 H))].
   destruct H as [Y [J K]]. subst P u. split;[reflexivity|]. split;[reflexivity|].
   exact (alternative_place d r rs G g gf R B Y).
 - destruct t as [|a b];[exact (False_rect _ (proj2 H))|].
   destruct H as [Y H].
   destruct (IH e a b _ R B H) as (A & L & U).
   split;[exact A|]. split;[exact (f_equal S L)|].
   exact (lift_suffix _ d e ds r rs G g gf a b _ Y U).
Qed.
