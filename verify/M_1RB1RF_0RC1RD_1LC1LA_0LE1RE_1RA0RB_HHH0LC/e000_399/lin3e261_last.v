From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e27_geo lin3e8_arith lin3e41_cyc lin3e257_exit lin3e257_gate.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma penultimate d s r :
 let rs:=rsOf s in let xs:=removelast (newLv (KR (dP d)) r rs) in
 LvD d -> InvLd d s -> Firstd d r rs -> (0<length rs)%nat ->
 xs<>[] /\ last xs 0=outR d r (length rs-1).
Proof.
 intros rs xs D ((_ & _ & G & _) & _) (_ & _ & H) J.
 change (GeoL (dlam d) (dkap d) rs) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rs with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct rs;[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (GeoL_removelast _ _ _ (proj1 (geoL_next _ _ (KR (dP d)) _ r G B))) as T.
 change (GeoL (dlam d) (dkap d) xs) in T.
 assert (E:length xs=length rs).
 { unfold xs,newLv. rewrite removelast_length,trR_length,map_length. lia. }
 assert (U:exists ys, xs=r::ys).
 { unfold xs,newLv. destruct (map _ _) as [|z t] eqn:Z0.
   - apply (f_equal (@length Z)) in Z0. rewrite length_map in Z0. cbn in Z0. lia.
   - destruct t; eexists;reflexivity. }
 destruct U as [ys ->]. split;[discriminate|].
 rewrite <-E. replace (length (r::ys)-1)%nat with (length ys) by (cbn;lia).
 exact (exit_value _ _ _ _ L T).
Qed.
Definition joins d e :=
 linkGB (dP d) (dlam d) (dkap d) (dh e) (dc e) (dlo e).
Lemma joins_last d e xs x G :
 xs<>[] -> last xs 0=x -> joins d e [x] G=true -> joins d e xs G=true.
Proof.
 intros H <-. destruct xs as [|y ys];[contradiction|]. intro B. exact B.
Qed.
