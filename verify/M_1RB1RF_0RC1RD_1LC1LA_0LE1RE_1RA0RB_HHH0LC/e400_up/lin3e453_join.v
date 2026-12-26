From BusyCoq Require TM.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e96_ind lin3e137_cnt lin3e137_end lin3e94_trunc lin3e452_place lin3e453_pinch lin3e453_spec lin3e451_pairs lin3e108_l1s lin3e452_six.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition TailZero m Fb a t Gx R dst :=
 let ka:=S m+2 in let i:=i0K ka+(a-2) in
 exists g,(3*Z.of_nat g=14-tokJ ka (i+2) 2)%Z /\
 dst=empty_pinch m Fb (last_side ka g (remaining_side ka i t Gx R)).
Theorem one_to_pinch m Fb a t Gx R c :
 a=nnL m-1 ->
 OneLeft (S m+2) a t Gx R (Lres m Fb) c ->
 exists dst, c -[tm]->+ dst /\ TailZero m Fb a t Gx R dst.
Proof.
 intros E (X & g & H & EL & D & ->).
 rewrite E in EL.
 eexists. split;[exact (proj2 (pinch_one m Fb X g _ H EL))|].
 exists g. exact (conj D eq_refl).
Qed.
Theorem zero_to_pinch m Fb a t Gx R c :
 let ka:=S m+2 in let i:=i0K ka+(a-2) in
 4<=a -> a+1=nnL m -> expOK i 2 -> (tokJ ka (i+2) 2<=14)%Z ->
 TrS ka a t Gx [] R (residual ka a 2 (Lres m Fb)) c ->
 exists dst, c -[tm]->+ dst /\ TailZero m Fb a t Gx R dst.
Proof.
 intros ka i A B E T S.
 destruct (zero_pair ka ltac:(unfold ka;lia) (nnL m) a t Gx R (Lres m Fb) c
   (proj1 (fitsL m)) A ltac:(lia) E T S) as (mid & P & End).
 destruct (one_to_pinch m Fb a t Gx R mid ltac:(lia) End) as (dst & J & Out).
 exists dst. exact (conj (progress_trans _ _ _ _ P J) Out).
Qed.
Lemma odd_count m : Nat.even m=false -> nnL m=kL m-i0K (S m+2).
Proof. intro E. unfold nnL. rewrite E. reflexivity. Qed.
Local Opaque kL nnL.
Lemma last_index6 : nnL 3=7840.
Proof.
 rewrite (odd_count 3 eq_refl). change (i0K (S 3+2)) with 5. destruct kL_vals as (_ & _ & _ & C & _).
 assert (B:Z.of_nat 7840=7840%Z) by (vm_compute;reflexivity). lia.
Qed.
Theorem pinch6 Fb Gx objs R c :
 TrL 6 7839 4 Gx objs R (residual 6 7839 2 (Lres 3 Fb)) c ->
 exists dst, c -[tm]->+ dst /\ TailZero 3 Fb 7839 4 Gx (runsL 6 objs R) dst.
Proof.
 exact (zero_to_pinch 3 Fb 7839 4 Gx (runsL 6 objs R) c
   ltac:(apply Nat.leb_le;vm_compute;reflexivity)
   ltac:(rewrite last_index6;reflexivity) (proj1 immediate6) (proj2 immediate6)).
Qed.
