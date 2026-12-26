From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e212_short lin3e36_resK lin3e213_pair lin3e115_entry lin3e216_room lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e35_size lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e221_blocks lin3e221_cross lin3e221_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mergeOK ka i t :=
 enables ka i t /\ valOKh ka i (2+t) /\ bandR ka i (2+t)=true.
Definition overOK ka i t w :=
 (signedM ka i (2+t) w+Z.of_nat (cOv (sizeM ka))<=0)%Z.
Definition frozenM ka i t w r :=
 WOv (sizeM ka) *> [S0]^^(residueM ka i (2+t) w) *> r.
Lemma less_floor ka i t : token_floor ka i (S t) -> token_floor ka i t.
Proof. intros (A & B). split;[exact A|]. intros j J. apply B. lia. Qed.
Theorem complete_merge ka nn b t w l r c :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 mergeOK ka (i6K ka b) t -> overOK ka (i6K ka b) t w ->
 pairState ka b t (Placed w) (two_more ka b l) r c ->
 let i:=i6K ka b in let j:=2+t in let d:=signedM ka i j w in
 atJ (sizeM ka) d=0%N /\
 Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv (sizeM ka)))%Z /\
 exists c', c -[tm]->+ c' /\ pairState ka (b+2) t (Returned (countM ka i j))
    l (frozenM ka i t w r) c'.
Proof.
 intros K F J (E & V & H) O (A & W & ->) i j d.
 change (4100<=w) in W. unfold overOK in O. fold i j d in O.
 pose proof (hl_K ka K) as L.
 destruct (cross_all ka nn b t l (trainS (PK ka) (N.of_nat w) r)
    (6*LpN (PK ka)) K F J A E ltac:(clear - L;lia)) as (Y & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 fold i j in Y,S1,U,D,P.
 destruct (regular_merge ka i j l (blocks ka i t) w r _ _ K ltac:(unfold j;lia)
   V H W Y S1 U D) as (rho & m & M & R).
 destruct (choose_merge ka i j rho m w l (blocks ka i t) 0 r M ltac:(lia))
   as (Q & _ & _ & Z0 & T).
 destruct (T O) as (B & X).
 split;[apply Z0;unfold d,signedM in O;lia|]. split;[exact B|].
 exists (walking ka (b+2) t (Returned (countM ka i j)) l (frozenM ka i t w r)).
 split.
 - exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ R (evstep_progress_trans _ _ _ _ Q X))).
 - exact (conj (less_floor _ _ _ (floor_out _ _ _ _ K F J E))
      (conj (carry_funds ka i j K Y) eq_refl)).
Qed.
Lemma ample_guard ka i t w z :
 3<=ka -> mergeOK ka i t -> S (sizeM ka)<=z ->
 (2*p4 z<=Z.of_nat w)%Z ->
 overOK ka i t w /\ (p4 z<=Z.of_nat (residueM ka i (2+t) w))%Z.
Proof.
 intros K (_ & _ & H) Q W. unfold bandR in H. apply Z.leb_le in H.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling (PK ka) (szPL ka 0 K) (remT ka i (2+t))
   ltac:(unfold PK;lia) ltac:(lia)) as M.
 change (2*billM ka i (2+t)<3*4^Z.of_nat (sizeM ka))%Z in M.
 rewrite <-p4_eq in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 assert (N:5<=sizeM ka) by (unfold sizeM,PEof,PK;lia). pose proof (lin3e38_lvk.p4_lin _ N) as U.
 rewrite <-p4_eq in U. pose proof (proj1 (cOv_spec (sizeM ka))).
 unfold overOK,residueM,remain,signedM. lia.
Qed.
