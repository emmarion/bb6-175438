From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_cross lin3e27_geo lin3e27_inv lin3e40_lvg lin3e257_gate lin3e315_prefix lin3e315_cut.
Import ListNotations.
From L3 Require Import lin3e316_wide.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fits_before d r j M :=
 let i:=Nat.pred j in
 muL (dlam d)^Z.of_nat i*vL (dlam d) (dkap d) r <=
 dlam d^Z.of_nat i*vL (dlam d) (dkap d) M.
Definition extends_to d r j := j=O \/ fits_before d r j (AP (dP d)).
Definition written d r st j :=
 removelast (trR (KR (dP d)) r (map gz (prefix_gaps d st j))).
Definition valid_writes d rs :=
 TrGL (dh d) (dc d) (dlam d) (dkap d) (dlo d) (AP (dP d)) rs.
Lemma wide_step d :
 LvD d -> LandOb (dcl d) (dP d) (dh d) (dc d) (dlo d) (AP (dP d)) ->
 forall r G t, r mod mZ (dh d)=dc d -> dlo d<=r<=AP (dP d) -> (4096<=G)%N ->
 CrossG [dcl d] (dP d) (gz G+4*r-KR (dP d)) t -> CrossG [dcl d] (dP d) r (G::t).
Proof.
 intros (_ & _ & _ & L & _) Land r G t R B H C.
 split;[lia|]. split;[exists (dcl d);split;[left;reflexivity|exact (Land r R B)]|exact (conj H C)].
Qed.
Theorem wide_prefix d st r j :
 LvD d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 (j<=length (rsOf st))%nat -> extends_to d r j ->
 CrossG [dcl d] (dP d) r (prefix_gaps d st j) /\
 valid_writes d (written d r st j) /\ length (written d r st j)=j /\
 outR d r j mod mZ (dh d)=dc d.
Proof.
 intros L W A F J [->|Fit].
 - split;[exact I|]. split;[apply TrGL_nil|]. split;[reflexivity|].
   rewrite <- (proj1 (prefix_exit d st r O L A F J)). exact (proj1 F).
 - destruct (wide_properties d L W) as [M [Land Gap]].
   pose proof (retained_first d r st j L A F) as [Res [Low Base]].
   destruct (TrGL_firstn _ _ _ _ _ _ (rsOf st) j (proj1 A)) as (C & B & G & V).
   assert (T:valid_writes d (firstn j (rsOf st))).
   { refine (conj C (conj _ (conj G V))). eapply Forall_impl;[|exact B].
     intros x X. cbv beta in X. lia. }
   assert (Len:length (firstn j (rsOf st))=j) by (rewrite firstn_length;lia).
   unfold fits_before in Fit. rewrite <-Len in Fit.
   destruct (e27_trail_next (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d)
     (AP (dP d)) (proj1 (proj2 L)) (CrossG [dcl d] (dP d)) (fun _=>I)
     (wide_step d L Land) Gap _ r T Res Base Low Fit) as (U & X & E & _ & Mod & _).
   rewrite Len in E. rewrite <- (proj1 (prefix_exit d st r j L A F J)).
   exact (conj U (conj X (conj E Mod))).
Qed.
