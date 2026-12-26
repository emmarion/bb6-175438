From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_exit lin3e257_gate lin3e257_budget lin3e257_link lin3e258_forecast lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e263_scheme lin3e263_rule lin3e257_div lin3e229_hit lin3e230_cost lin3e273_merge.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition landing d x g :=
 let P:=dP d in let Y:=hitValue P x (Z.of_N g) in let n:=(2*S P+2)%nat in
 0<=Y /\ 2*Y<=5*4^Z.of_nat n /\
 gate n (dkc d) (djc d) (dkk d) (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true.
Definition funds d x g gf :=
 let P:=dP d in
 landing d x g /\ 0<=thirdGap P gf /\
 2<=token P x g /\ B0of P (dM d)<=token P x g-2.
Definition payable d r (v:fields) :=
 let '(n,_,a,b):=v in let x:=outR d r n in
 x<=dM d /\ match a,b with
 | Some g,Some gf=>funds d x g gf
 | _,_=>True end.
Lemma paid_free d mode Q s r :
 dated mode Q (brief s) -> fullAt Q=false -> payable d r (brief s) ->
 localOK d r (brief s).
Proof.
 intros (_ & P & _) C. unfold fullAt in C. apply Nat.eqb_neq in C.
 rewrite <-P,brief_phase in C.
 destruct s as [[[n G] [g|]] [gf|]];[exfalso;exact (C eq_refl)|..];exact (fun h=>h).
Qed.
Local Opaque outR token bill KR thirdGap.
Lemma paid_room d r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 let x:=last (newLv (KR (dP d)) r rs) 0 in
 LvD d -> InvLd d s -> Firstd d r rs -> payable d r v ->
 roomR d r (length rs) /\ x=outR d r (length rs) /\ funds d x g gf /\
 2<=payment d r v /\ B0of (dP d) (dM d)<=Z.of_N (Z.to_N (payment d r v)-2).
Proof.
 intros s v x D I0 F B.
 pose proof (proj2 (scalar_room d s r D I0 F) (proj1 B)) as C.
 assert (E:x=outR d r (length rs)) by exact (scalar_exit d s r D I0 F).
 assert (H:funds d (outR d r (length rs)) g gf) by exact (proj2 B).
 destruct (proj2 (proj2 H)) as [A R].
 change (2<=payment d r v) in A.
 change (B0of (dP d) (dM d)<=payment d r v-2) in R.
 refine (conj C (conj E (conj _ (conj A _))));[rewrite E;exact H|lia].
Qed.
Lemma paid_forecast d e rs G g gf z u r :
 let s:lst:=(rs,G,Some g,Some gf) in
 LvD d -> ChD d e -> InvLd d s -> Firstd d r rs -> initialD d e s z u ->
 payable d r (brief s) -> forecast d r (brief s)=u.
Proof.
 intros s D C H F B A.
 destruct (paid_room d r rs G g gf D H F A) as (M & X & T & _).
 pose proof (proj1 (routed d e rs G g gf z r u D C B F M (proj1 (proj2 (proj2 T))))) as E.
 rewrite X in E. exact E.
Qed.
