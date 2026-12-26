From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e229_last lin3e27_geo lin3e8_arith lin3e38_up.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exitR l k r n :=
 ((muL l ^ Z.of_nat n * vL l k r / l ^ Z.of_nat n)-k)/(l-1).
Lemma exact_quotient a b c : b<>0 -> b*c=a -> a/b=c.
Proof. intros H <-. rewrite Z.mul_comm,Z.div_mul by assumption. reflexivity. Qed.
Lemma exit_value l k r xs :
 2<=l -> GeoL l k (r::xs) ->
 last (r::xs) 0=exitR l k r (length xs).
Proof.
 intros L H. unfold exitR.
 rewrite <- (geo_last _ _ _ _ H).
 rewrite Z.mul_comm,Z.div_mul by (apply Z.pow_nonzero;lia).
 symmetry. apply exact_quotient;[lia|unfold vL;ring].
Qed.
Theorem scalar_exit d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 last (newLv (KR (dP d)) r (rsOf s)) 0 =
 exitR (dlam d) (dkap d) r (length (rsOf s)).
Proof.
 intros D (( _ & _ & G & _) & _) (_ & _ & H).
 change (GeoL (dlam d) (dkap d) (rsOf s)) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rsOf s with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct (rsOf s);[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ (KR (dP d)) _ r G B)) as T.
 unfold newLv.
 assert (E:length (trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf s)))=S (length (rsOf s)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR (KR (dP d)) r (map (gOut (KR (dP d))) (rsOf s))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E |- *. injection E as E. rewrite <-E. exact (exit_value _ _ _ _ L T).
Qed.
