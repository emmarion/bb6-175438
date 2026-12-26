From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e41_tow lin3e38_lvl.
Import ListNotations.
From L3 Require Import lin3e268_profile lin3e257_measured lin3e262_seed lin3e42_fast lin3e229_window lin3e20_zone lin3e288_lifts lin3e288_class lin3e287_level lin3e245_window lin3e288_table lin3e37_winc.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition standard ka v y w :=
 table_at ka v (ka+7) (ka+8) y (ka+9) (ka+10) w.
Lemma standard_shape ka v y w i :
 let d:=standard ka v y w i in
 dP d=PL ka (S i) /\ dh d=ka+5+2*i /\ djc d=S (dh d).
Proof.
 intros d. unfold d,standard,table_at,profile.
 destruct i as [|[|i]].
 - change (PL ka 1=PL ka 1 /\ ka+5=ka+5+2*0 /\ ka+6=S (ka+5)). lia.
 - change (PL ka 2=PL ka 2 /\ ka+7=ka+5+2*1 /\ ka+8=S (ka+7)). lia.
 - rewrite higher_size. split;[reflexivity|].
   destruct i as [|[|i]].
   + change (ka+9=ka+5+2*2 /\ ka+10=S (ka+9)). lia.
   + change (ka+11=ka+5+2*3 /\ ka+12=S (ka+11)). lia.
   + change (width ka (S (S i))=ka+5+2*S (S (S (S i))) /\
       S (width ka (S (S i)))=S (width ka (S (S i)))). unfold width. lia.
Qed.
Lemma standard_room ka i :
 3<=ka -> S (ka+5+2*i)<=PL ka (S i).
Proof.
 intro K. induction i as [|i IH].
 - change (S (ka+5+2*0)<=Pnx (PK ka)).
   unfold Pnx. pose proof (P_ka ka K). lia.
 - change (S (ka+5+2*S i)<=Pnx (PL ka (S i))). unfold Pnx. lia.
Qed.
Theorem standard_regular ka v y w i :
 3<=ka -> regular (standard ka v y w i).
Proof.
 intro K. destruct (standard_shape ka v y w i) as (P & H & J).
 unfold regular. rewrite P. split;[exact (regA_PL ka _ K)|].
 split;[rewrite H;exact (standard_room ka i K)|exact J].
Qed.
Lemma root_gates ka v : lifts ka v -> gates (lowD ka v).
Proof. intros L a A. apply orb_true_iff. left. exact (L a A). Qed.
Lemma middle_gates ka y : lifts3 ka y -> gates (middle ka y).
Proof. intros L a A. apply orb_true_iff. left. exact (L a A). Qed.
Theorem standard_uniform ka v y w n :
 3<=ka -> lifts ka v -> lifts3 ka y ->
 (forall i,S (S i)<n -> gates (higher ka (ka+9) (ka+10) w i)) ->
 uniform n (standard ka v y w).
Proof.
 intros K R M H i I0. split;[exact (standard_regular _ _ _ _ _ K)|].
 destruct i as [|[|i]].
 - exact (root_gates ka v R).
 - exact (middle_gates ka y M).
 - exact (H i I0).
Qed.
