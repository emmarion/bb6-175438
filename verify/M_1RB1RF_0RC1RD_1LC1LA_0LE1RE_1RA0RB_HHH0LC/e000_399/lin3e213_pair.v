From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3c3_marker lin3e93_sweep lin3r19_jump lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_edge.
Import ListNotations.
From L3 Require Import lin3e126_dv lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e115_entry lin3e209_supply lin3e212_merge lin3e212_short lin3e203_ret.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma scale_guard q p d :
 5<=S p -> S p+3<=q<=2*S p ->
 (p4 q-3*p4 (S (S p))<d)%Z ->
 reserve q (S p) d /\ 28*q+36<=gap p.
Proof.
 intros P Q D. pose proof (base_range q).
 pose proof (p4_lin _ P) as A. rewrite <-p4_eq in A.
 pose proof (gapZ p).
 assert (Y:(p4 (S (S (S (S p))))<=p4 q)%Z).
 { rewrite !p4_eq. apply Z.pow_le_mono_r;lia. }
 rewrite (fourS (S (S (S p)))),(fourS (S (S p))),(fourS (S p)) in Y.
 rewrite (fourS (S p)) in D. unfold reserve,value. lia.
Qed.
Definition sizeM ka := PEof (PK ka).
Definition countT ka := tsize (P0K ka).
Definition firstT ka := countT ka-1.
Definition total ka a v rho n :=
 mass (family ka) rho (N.to_nat n) (N.to_nat (avail ka a v)).
Lemma ranges ka : 3<=ka ->
 countT ka=S (firstT ka) /\ 5<=countT ka /\
 countT ka+3<=sizeM ka<=2*countT ka.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lZ ka K).
 unfold firstT,countT,tsize,sizeM,PEof,PK. lia.
Qed.
Lemma fits ka a v rho n : 3<=ka -> shortfall ka a v rho n ->
 reserve (sizeM ka) (countT ka) (margin ka a v) /\ 28*sizeM ka+36<=gap (firstT ka).
Proof.
 intros K (_ & E & _ & G & L & _).
 destruct (ranges ka K) as (C & P & Q).
 rewrite C in P,Q |- *. apply scale_guard;[exact P|exact Q|].
 unfold margin. rewrite <-C. unfold countT,sizeM. rewrite <-p4_eq in L. lia.
Qed.
Lemma at_start ka a v rho n : shortfall ka a v rho n ->
 ready (sizeM ka) (margin ka a v) (total ka a v rho n).
Proof.
 intro H. pose proof (proj1 (contact_law _ _ _ _ _ H)) as A.
 destruct A as (U & J & T & R & E).
 split;[exact (conj J (conj R E))|]. split;[exact T|].
 destruct H as (L & D & _ & _ & _ & _).
 set (F:=family ka). set (j:=indexAt ka a v). set (h:=leftAt ka a v).
 assert (S1:(rho<=maxSN F)%N) by (change (rho<=LpN (PEof (PK ka))-1)%N;lia).
 pose proof (used_psi F rho rho (or_introl eq_refl) S1 (N.le_refl _)) as X.
 rewrite N.sub_diag in X.
 unfold demand in D. change (Z.of_N (usedFN F rho rho)) with (Z.of_N (usedFN (FE (PEof (PK ka)) tE) rho rho)) in X.
 assert (Y:offset F rho (N.to_nat (avail ka a v))=target ka a v).
 { unfold offset,target,margin,F in *. lia. }
 assert (J0:(target ka a v<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F rho _ (or_introl eq_refl) (N.le_refl _) S1).
   unfold offset in Y. lia. }
 pose proof (proj1 (exact_stop F _ (or_introl eq_refl) J0)) as C.
 change (cutoff F j h (target ka a v)) in C.
 pose proof (cutoff_le F _ _ _ rho (or_introl eq_refl) C ltac:(unfold offset in Y;lia)).
 destruct C as (_ & V & _).
 change (mass F j (total ka a v rho n-(cellsFN F j+h)) h=total ka a v rho n).
 unfold total,mass. fold F. unfold offset,psi in V,Y. lia.
Qed.
From L3 Require Import lin3e83_law lin3e9_inv lin3e212_edge.
Local Open Scope nat_scope.
Definition waiting ka a l := ls l (btoks [Z.to_N (tok1 ka (i6K ka a))]).
Definition endpart y r := Dv *> [S0]^^y *> r.
Definition hit ka a v rho n l y r :=
 contact ka a v l (mk6 *> end_train (countT ka) y r) rho n.
Definition mergeTrace ka a v rho n l y r mid last :=
 let q:=sizeM ka in let p:=firstT ka in let d:=margin ka a v in
 let B:=total ka a v rho n in let left:=waiting ka a l in let rest:=endpart y r in
 let c:=hit ka a v rho n l y r in
 PairInv q (countT ka) d B left rest c /\ c -[tm]->* mid /\
 PairInv (S q) p (advance q p d) (carry B (gap p)) left rest mid /\
 mid -[tm]->* last /\ tailState q (countT ka) d B left rest last.
Lemma split_train t y r : 1<=t ->
 mk6 *> end_train t y r = trainR (dts t) (endpart y r).
Proof.
 destruct t as [|t];[lia|]. intros _. unfold end_train. replace (S t-1) with t by lia. reflexivity.
Qed.
Theorem merge_contact ka a v rho n l y r :
 3<=ka -> shortfall ka a v rho n ->
 exists mid last, mergeTrace ka a v rho n l y r mid last.
Proof.
 intros K H. destruct (fits _ _ _ _ _ K H) as (F & G).
 destruct (ranges _ K) as (E & U & _).
 assert (A:PairInv (sizeM ka) (countT ka) (margin ka a v)
     (total ka a v rho n) (waiting ka a l) (endpart y r) (hit ka a v rho n l y r)).
 { split;[exact F|]. split;[exact (at_start _ _ _ _ _ H)|].
   unfold hit. rewrite split_train by lia.
   unfold contact,point,counter,atJ,atH,threshold,indexAt,leftAt,target,
      total,waiting,evenF,family,sizeM. reflexivity. }
 pose proof A as A0. rewrite E in A.
 destruct (across_train _ _ _ _ _ _ _ A G) as (m & z & P & M & R & Y).
 exists m,z. split;[exact A0|]. split;[exact P|]. split;[exact M|]. split;[exact R|].
 rewrite <-E in Y. exact Y.
Qed.
