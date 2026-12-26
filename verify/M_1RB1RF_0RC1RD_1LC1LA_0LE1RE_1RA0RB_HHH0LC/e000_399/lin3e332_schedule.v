From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e94_trunc lin3e332_fast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition send ka i j := Z.to_N (quick ka i j-2).
Definition drop ka i n G k :=
 map (send ka i) (seq (2+k) (n-k)) ++ skipn (k-n) [G].
Lemma drop_ok ka i n G k : drop ka i n G k = skipn k (GsT ka i n G).
Proof.
 unfold drop,GsT. rewrite skipn_app,length_map,length_seq,skipn_map,skipn_seq94.
 unfold send. f_equal. apply map_ext. intro j. now rewrite quick_eq.
Qed.
Definition short_unit ka i n m k G :=
 let t:=quick ka (i+2) (m+3) in
 let rest:=drop ka i n G (S m) in
 OLean k (PK ka-k-1) (Z.to_N t)
   (Z.to_N (Z.of_N (hd 0%N rest)-4*((t-14)/3)-12)) (tl rest).
Lemma head_drop {A} (l:list A) k x :
 hd x (skipn k l)=nth k l x /\ tl (skipn k l)=skipn (S k) l.
Proof.
 revert l. induction k as [|k IH]; intros [|a l]; try (split;reflexivity). apply IH.
Qed.
Lemma short_ok ka i n m k G : short_unit ka i n m k G = leanT ka i n m k G.
Proof.
 unfold short_unit,leanT. cbv zeta. rewrite quick_eq,drop_ok.
 destruct (head_drop (GsT ka i n G) (S m) 0%N) as [-> ->]. reflexivity.
Qed.
Definition long_unit ka i n m G :=
 (Z.to_N ((14-quick ka (i+2) (m+3))/3),
   map (send ka i) (seq (m+3) (n-S m)) ++ [G]).
Lemma long_ok ka i n m G : long_unit ka i n m G=objT ka i n m G.
Proof.
 unfold long_unit,objT,send. rewrite quick_eq. f_equal. f_equal. apply map_ext.
 intro j. now rewrite quick_eq.
Qed.
Fixpoint schedule ka i n G os (ms:list (nat*option nat)) :=
 match ms with
 | [] => os
 | (m,b)::rest =>
   let o:=match b with
    | None => OFull (long_unit ka i n m G)
    | Some k => short_unit ka i n m k G end in
   schedule ka (i+2) (m+1) (L6K ka) (o::os) rest
 end.
Lemma schedule_ok ka ms : forall i n G os,
 schedule ka i n G os ms=trlO ka i n G os ms.
Proof.
 induction ms as [|[m [k|]] ms IH]; intros; cbn [schedule trlO]; [reflexivity| |].
 - rewrite short_ok. apply IH.
 - rewrite long_ok. apply IH.
Qed.
