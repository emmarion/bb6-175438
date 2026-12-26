From L3 Require lin3s6_kd.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_window.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e184_edge.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e223_place lin3e224_guard lin3e224_cross lin3e38_fin lin3e34_tr lin3e27_inv lin3e27_geo lin3e38_up lin3e38_inv lin3e30_carry lin3e38_k2.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition UpInv ka := InvL (upperP ka) (ka+5) (c2K ka) lam2 (kap2K ka) (lo2K ka) (M2K ka).
Definition UpPre ka d st :=
 PreZ (upperP ka) (ka+5) (c2K ka) lam2 (kap2K ka) (lo2K ka) (M2K ka) d (Some st).
Definition zone ka st := lin3e38_up.zoneOf (upperP ka) (Some st) [].
Definition startL G : lst := ([],G,None,None).
Definition tollL P := lin3d25_window.UoN P+lin3s6_kd.KdC P.
Definition afterL ka d G : lst :=
 let P:=upperP ka in
 ([d],bigSix ka,Some (Z.to_N (gz G+4*d-KR P-tollL P)),None).
Lemma no_higher ka d st st' : (3<=ka)%nat -> UpPre ka d st ->
 (forall X:N, upP (upperP ka) lam2 (kap2K ka) (M2K ka)
  (fun _ _ _ => None) 0 0 0 (Z.of_N X) d (Some st) []=Some (X,st',[])) ->
 UpInv ka st' /\ forall X:N, AscV (upperP ka) (Z.of_N X) d (zone ka st) X (zone ka st').
Proof.
 intros K H U.
 assert (A:forall X:N, AscV (upperP ka) (Z.of_N X) d (zone ka st) X (zone ka st') /\ UpInv ka st').
 { intro X. destruct (upP_ok _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => None) 0 0 0
      (lvk2_K ka K) ltac:(intros;discriminate) _ _ _ _ _ _ _ (U X) H) as (T & V & _).
   exact (conj T V). }
 split;[exact (proj2 (A 0%N))|intro X;exact (proj1 (A X))].
Qed.
Theorem initial_upper ka d G : (3<=ka)%nat -> upperOK ka d ->
 B0of (upperP ka) (M2K ka)<=Z.of_N G ->
 UpInv ka (afterL ka d G) /\ forall X:N,
 AscV (upperP ka) (Z.of_N X) d (zone ka (startL G)) X (zone ka (afterL ka d G)).
Proof.
 intros K (C & B & Band & V) H.
 assert (L:d<=M2K ka).
 { unfold M2K. apply Z.div_le_lower_bound;[lia|].
   unfold D02K,upperP in Band. lia. }
 apply no_higher;[exact K| |].
 - split;[split;[apply TrGL_nil|exact H]|exact (conj C (conj B V))].
 - intro X.
   assert (A:lin3e38_up.capSb lam2 (kap2K ka) (M2K ka) d []=true).
   { unfold lin3e38_up.capSb. apply Z.leb_le.
     cbn [length Z.of_nat Z.pow]. unfold vL,lam2. lia. }
   unfold upP,upL,startL. rewrite A,N2Z.id. reflexivity.
Qed.
