From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e27_geo.
Import ListNotations.
From L3 Require Import lin3e316_cross lin3e227_upper lin3e257_measured lin3e323_land.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition last_cap d r n :=
 muL (dlam d)^Z.of_nat n*vL (dlam d) (dkap d) r <=
 dlam d^Z.of_nat n*vL (dlam d) (dkap d) (AP (dP d)).
Lemma start_wide ka v s :
 let d:=lowD ka v in (3<=ka)%nat -> InvLd d s ->
 valid_writes d (rsOf s).
Proof.
 intros d K [(U & B & G & P) _].
 destruct (bottom_ledger ka v K) as (_ & _ & L & _).
 refine (conj U (conj _ (conj G P))).
 eapply Forall_impl;[|exact B]. intros x H. cbv beta in H.
 exact (conj (proj1 H) (Z.le_trans _ _ _ (proj2 H) L)).
Qed.
Definition run_to_end P r xs := trR (KR P) r (map gz (gapsOf P xs)).
Lemma floor_gap d xs G :
 let P:=dP d in
 LvD d -> InvLd d (xs,G,None,None) ->
 (4096<=G)%N /\ KR P+tollL P+4104<=Z.of_N G.
Proof.
 intros P D [_ H].
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K & _).
 change (0<=KR P+tollL P) in K.
 change (B0of P (dM d)<=Z.of_N G) in H.
 unfold B0of in H. unfold tollL in *. lia.
Qed.
Lemma gap_paid P G x :
 0<=tollL P -> KR P+tollL P+4104<=Z.of_N G -> 0<=x ->
 0<=gz G+4*x-KR P /\ 0<=gz G+4*x-KR P-tollL P.
Proof. unfold gz. intros. lia. Qed.
