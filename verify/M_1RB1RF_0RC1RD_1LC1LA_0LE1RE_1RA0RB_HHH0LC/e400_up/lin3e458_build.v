From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e331_unit lin3e108_l1s lin3e332_fast lin3e331_pack lin3e332_schedule lin3e451_plan lin3e458_cache.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Section Batch.
Variable ka:nat.
Variable token:nat->nat->Z.
Definition emit i j := Z.to_N (token i j-2).
Definition dropG i n G k :=
 map (emit i) (seq (2+k) (n-k)) ++ skipn (k-n) [G].
Definition small i n m k G :=
 let t:=token (i+2) (m+3) in
 let rest:=dropG i n G (S m) in
 OLean k (PK ka-k-1) (Z.to_N t)
   (Z.to_N (Z.of_N (hd 0%N rest)-4*((t-14)/3)-12)) (tl rest).
Definition large i n m G :=
 (Z.to_N ((14-token (i+2) (m+3))/3),
   map (emit i) (seq (m+3) (n-S m)) ++ [G]).
Fixpoint build i n G os (ms:list (nat*option nat)) :=
 match ms with
 | [] => os
 | (m,b)::rest =>
   let o:=match b with
    | None => OFull (large i n m G)
    | Some k => small i n m k G end in
   build (i+2) (m+1) (L6K ka) (o::os) rest
 end.
Hypothesis val:forall i j,token i j=quick ka i j.
Lemma emit_ok i js : map (emit i) js=map (send ka i) js.
Proof. apply map_ext. intro j. unfold emit,send. rewrite val. reflexivity. Qed.
Lemma small_ok i n m k G : small i n m k G=short_unit ka i n m k G.
Proof. unfold small,short_unit,dropG,drop. rewrite val,emit_ok. reflexivity. Qed.
Lemma large_ok i n m G : large i n m G=long_unit ka i n m G.
Proof. unfold large,long_unit. rewrite val,emit_ok. reflexivity. Qed.
Theorem build_ok ms : forall i t G os,
 build i t G os ms=schedule ka i t G os ms.
Proof.
 induction ms as [|[m [k|]] ms IH];intros;cbn [build schedule];[reflexivity| |].
 - rewrite small_ok. apply IH.
 - rewrite large_ok. apply IH.
Qed.
End Batch.
Definition packed6 :=
 let f:=tokens 6 1744 in
 let pre:=map (emit f 7842) [2;3;4;5] ++ [L6K 6] in
 let os:=build 6 f 6976 1740 (L6K 6) [] (tl six_plan) in
 match pack 6 pre os with
 | None => None
 | Some (ks,gs) => Some (ks++[packA gs (PK 6) (Z.to_N ((14-f 6976 1742)/3))]) end.
