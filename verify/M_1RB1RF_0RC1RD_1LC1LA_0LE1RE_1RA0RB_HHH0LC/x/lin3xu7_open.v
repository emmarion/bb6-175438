(* lin3xu7_open: THE LINE'S OPENING FOR EVERY LEVEL (stage lin3xu7, question Q6').  Proves no level, joins nothing, simulates no tape.
   openTest ka holds for every ka >= 5 except 7, 15, 19, 31, 32, 39, 62, 67; so at every line level (ka = 1 mod 4) from 5 on.  From 92 on nothing is evaluated at the level. *)
From L3 Require lin3x06_open lin3e492_quick lin3xu7_next lin3xu7_high lin3x21_open lin3ex6_open.
From Coq Require Import List Arith ZArith Lia Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition sweepK (i j:Z) : Z := (1021*1025*1479*1021^(j-2)*2^(4*i-6-8*(j-2)))%Z.
Lemma sweep_yq ka i j : (1021*1025*lin3e83_law.Yq ka i j=sweepK (Z.of_nat i) (Z.of_nat j)*(87+30*lin3e93_sweep.p4 ka))%Z \/ j<2.
Proof.
 destruct (le_lt_dec 2 j) as [J|J];[left|right;exact J].
 unfold lin3e83_law.Yq,lin3e83_law.cqK,lin3e83_law.uK,sweepK. rewrite lin3e83_law.p2_pow,lin3e93_sweep.p4_eq. replace (Z.of_nat (j-2)) with (Z.of_nat j-2)%Z by lia. ring.
Qed.
Lemma sweep_ok ka i j L : lin3xu7_next.nextT (sweepK (Z.of_nat i) (Z.of_nat j)) L=true -> 2<=j -> L+2<=ka -> lin3e492_quick.next_test_at ka i j 6=true.
Proof. intros T J K. destruct (sweep_yq ka i j) as [Y|Y];[|exfalso;lia]. exact (lin3xu7_next.next_all ka i j L _ T K Y). Qed.
(* the five parts, each from its own level on *)
Theorem sweep_9 ka : 37<=ka -> lin3e492_quick.next_test_at ka 9 2 6=true.
Proof. intro K. apply (sweep_ok ka 9 2 35);[vm_compute;reflexivity|lia|lia]. Qed.
Theorem sweep_17 ka : 55<=ka -> lin3e492_quick.next_test_at ka 17 4 6=true.
Proof. intro K. apply (sweep_ok ka 17 4 53);[vm_compute;reflexivity|lia|lia]. Qed.
Theorem sweep_25 ka : 73<=ka -> lin3e492_quick.next_test_at ka 25 6 6=true.
Proof. intro K. apply (sweep_ok ka 25 6 71);[vm_compute;reflexivity|lia|lia]. Qed.
Theorem sweep_33 ka : 91<=ka -> lin3e492_quick.next_test_at ka 33 8 6=true.
Proof. intro K. apply (sweep_ok ka 33 8 89);[vm_compute;reflexivity|lia|lia]. Qed.
Lemma high45 : lin3xu7_high.highT 45=true. Proof. vm_compute. reflexivity. Qed.
Theorem landing ka : 47<=ka -> lin3e498_short.high_test ka 9 0 (ka+9)=(true,true) /\ lin3e495_res.upper_res ka 9 0 1=3%Z.
Proof. intro K. split;[exact (lin3xu7_high.high_all ka 45 high45 ltac:(lia))|exact (lin3xu7_high.high_three ka 45 high45 ltac:(lia))]. Qed.
Theorem open_far ka : 91<=ka -> lin3x21_open.openTest ka=true.
Proof.
 intro K. unfold lin3x21_open.openTest,lin3x06_open.youngTest,lin3x06_open.widthY.
 destruct (Nat.eqb_spec ka 22);[lia|]. destruct (Nat.eqb_spec ka 23);[lia|].
 destruct (landing ka ltac:(lia)) as (A & B). rewrite (sweep_9 ka),(sweep_17 ka),(sweep_25 ka),(sweep_33 ka),A,B by lia. reflexivity.
Qed.
Definition closed : list nat := [7;15;19;31;32;39;62;67].
Lemma open_near : forallb (fun k=>Bool.eqb (lin3x21_open.openTest k) (negb (existsb (Nat.eqb k) closed))) (seq 5 86)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* the test, exactly, at every level from 5 on *)
Theorem open_exact ka : 5<=ka -> (lin3x21_open.openTest ka=true <-> ~In ka closed).
Proof.
 intro K. destruct (le_lt_dec 91 ka) as [L|L].
 - split;intro H;[|exact (open_far ka L)]. cbn [closed In]. lia.
 - pose proof (proj1 (forallb_forall _ _) open_near ka ltac:(apply in_seq;lia)) as T. cbv beta in T. apply eqb_prop in T. rewrite T,negb_true_iff.
   rewrite <-not_true_iff_false,existsb_exists. split;intros H I;apply H;[exists ka;split;[exact I|apply Nat.eqb_refl]|].
   destruct I as (x & X & E). apply Nat.eqb_eq in E. subst x. exact X.
Qed.
Theorem open_all ka : 68<=ka -> lin3x21_open.openTest ka=true.
Proof. intro K. apply (proj2 (open_exact ka ltac:(lia))). cbn [closed In]. lia. Qed.
(* THE LINE: every level 1 mod 4 from 5 on, no exception *)
Theorem open_line ka : 5<=ka -> ka mod 4=1 -> lin3x21_open.openTest ka=true.
Proof.
 intros K M. apply (proj2 (open_exact ka K)). intro I. cbn [closed In] in I.
 repeat (destruct I as [<-|I];[discriminate M|]). exact I.
Qed.
Theorem ready_all ka : lin3ex6_open.openReady ka.
Proof. intros K M. exact (open_line ka ltac:(lia) M). Qed.
