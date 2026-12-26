From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker lin3r19_jump lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e203_ret lin3e36_resK lin3e213_pair lin3e212_edge lin3e115_entry lin3e212_place lin3e214_end lin3e214_five lin3e215_cut lin3e216_gap lin3e203_parent lin3e201_apply lin3e216_five lin3e218_pair lin3e218_zero lin3e218_return lin3e89_pop lin3e83_law lin3e219_cost lin3e115_e2 lin3e92_inv lin3e219_path lin3e35_wok lin3e220_merge lin3e220_branches lin3e220_path lin3e221_blocks lin3e221_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition massStart ka a v :=
 Z.to_nat (gainM ka (i6K ka a) 2-3-psi (family ka) 0-margin ka a v).
Definition returnCount n a v g :=
 let ka:=S (S n)+2 in
 count0 (depth n) (outputV n a v g)
  (massO (countT ka) (massStart ka a v) g+trainMass (sizeV (t0 n))).
Definition rearTrains n g h r :=
 mk6 *> end_train (countT (S (S n)+2)) g (mk6 *> end_train (sizeV (t0 n)) h r).
Lemma mass_exact ka a v rho k :
 shortfall ka a v rho k -> total ka a v rho k=massStart ka a v.
Proof.
 intros (J & D & G & _).
 assert (H:(rho<=maxSN (family ka))%N)
    by (change (rho<=LpN (PEof (PK ka))-1)%N;lia).
 pose proof (used_psi (family ka) rho rho (or_introl eq_refl) H (N.le_refl _)) as X.
 rewrite N.sub_diag in X.
 change (Z.of_N (usedFN (family ka) rho rho)=
   lin3e212_merge.debit (PK ka) (remT ka (i6K ka a) 2)) in D.
 change (3*Z.of_N rho+Z.of_N k+3=gainM ka (i6K ka a) 2)%Z in G.
 unfold total,mass,massStart,margin. unfold psi in X |- *. lia.
Qed.
Lemma return_exact n a v rho k g :
 shortfall (S (S n)+2) a v rho k ->
 freeRun n a v rho k g=returnCount n a v g.
Proof.
 intro H. unfold freeRun,outputB,returnCount.
 rewrite (mass_exact _ _ _ _ _ H). reflexivity.
Qed.
Theorem short_start ka nn a v l R :
 3<=ka -> fitsK ka nn -> a+4<=nn -> EntryOKb ka a=true ->
 (p4 (S (countT ka))<=Z.of_nat v<=3*p4 (S (countT ka)))%Z ->
 exists rho n, shortfall ka a v rho n /\
 unitA ka a v (two_more ka a l) R -[tm]->+
 merged ka a l (N.of_nat (tailgap ka a v)) (mk6 *> R) rho n.
Proof.
 intros K F A B V.
 destruct (place ka nn a v K F ltac:(lia) B V) as (T & _).
 destruct (tests ka a K B) as (G & D & C & W & M).
 set (X:=Z.to_N (tok1 ka (i4K ka a))).
 set (g:=Z.to_nat (tok1 ka (i4K ka a)-2-roomK ka (a+2))).
 pose proof (tok1_ge ka nn K F a ltac:(lia)) as HX. unfold i4K in X,G,g.
 destruct (reach_merge ka nn K F a l X (mk6 *> R) g (N.of_nat (tailgap ka a v))
  (hK ka) _ A ltac:(unfold X;lia) ltac:(unfold X;lia)
  ltac:(unfold g,X;lia) D C W ltac:(lia) eq_refl M) as (rho & n & I & U & E & O & P).
 exists rho,n. split;[|exact P].
 unfold shortfall. cbv zeta. split;[exact I|]. split;[exact E|]. split;[exact O|].
 pose proof (scales ka K). unfold countT in V. unfold avail. lia.
Qed.
Theorem partial_merge n nn a v l g h r c :
 let ka:=S (S n)+2 in
 ready_pair n nn a v g h ->
 pairState ka a 0 (Placed (tailgap ka a v)) (two_more ka a l) (rearTrains n g h r) c ->
 (0<margin ka a v)%Z /\ (3*p4 (depth n)<=Z.of_nat (returnCount n a v g))%Z /\
 (196*p4 (depth n)<=Z.of_nat (residue0 (depth n) (outputV n a v g) h))%Z /\
 exists c', c -[tm]->+ c' /\
 pairState ka (a+2) 0 (Returned (returnCount n a v g)) l (suffix8 n a v g h r) c'.
Proof.
 intros ka (F & J & G & B & (Y & Y1) & A) (_ & _ & ->).
 set (t:=sizeV (t0 n)). set (R:=mk6 *> end_train t h r).
 assert (K:3<=ka) by (unfold ka;lia).
 destruct (short_start ka nn a v l (end_train (countT ka) g R) K F J G B)
   as (rho & k & H & M).
 destruct (positive_pair ka a v rho k l g R K H) as (_ & _ & mid & last & T).
 pose proof T as (_ & X & _ & X1 & L).
 destruct (early_contact _ _ _ _ _ l g R K H) as (U & _ & D).
 destruct (dv_stop _ _ _ _ _ _ _ _ (train_sizes ka K) (high ka a v K G) Y L)
   as (Z0 & P).
 destruct (scale_room n) as (D1 & E & _).
 pose proof (two_inputs ka a v rho k l g t h r K G
    (Nat.le_trans 1 10 _ ltac:(lia) D1) E Y1 Z0) as I.
 destruct (to_stack n a v rho k g l h r mid last _ T I A) as (W & S1).
 pose proof (return_lower n a v rho k g H) as C.
 rewrite (return_exact _ _ _ _ _ g H) in C.
 split;[exact D|]. split;[exact C|]. split;[exact W|].
 exists (stackOut n a v rho k g l h r). split.
 - eapply progress_trans;[exact M|].
   eapply evstep_progress_trans;[exact U|].
   eapply evstep_progress_trans;[exact X|].
   eapply evstep_progress_trans;[exact X1|].
   eapply evstep_progress_trans;[exact P|exact S1].
 - destruct (tests _ _ K G) as (_ & V & Cap & _).
   split;[split;[exact (proj1 (floor_out ka nn a 0 K F J (conj V Cap)))|intros j B0;lia]|].
   split;[exact (train_funds n _ C)|].
   rewrite <- (return_exact _ _ _ _ _ g H). reflexivity.
Qed.
