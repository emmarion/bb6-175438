From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e115_entry lin3e35_wok lin3e92_crossz lin3e92_inv lin3e83_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma exponent_base ka :
 hK ka=(2*(ka/2)+5)%nat.
Proof.
 pose proof (Nat.div_mod ka 2 ltac:(lia)). pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)).
 unfold hK. destruct (Nat.odd ka) eqn:E.
 - apply Nat.odd_spec in E. destruct E as [m D]. lia.
 - assert (Ev:Nat.even ka=true) by (unfold Nat.odd in E;now apply negb_false_iff).
   apply Nat.even_spec in Ev. destruct Ev as [m D]. lia.
Qed.
Lemma exponent_shift ka a :
 4*Z.of_nat (i8K ka a)-6-8*Z.of_nat (3-2) = 2*Z.of_nat (hK ka)+4*Z.of_nat a.
Proof. rewrite exponent_base. unfold i8K,i0K. lia. Qed.
Theorem guard_offset ka a : valOKh ka (i8K ka a) 3 <-> (1<=a)%nat.
Proof. unfold valOKh. rewrite exponent_shift. lia. Qed.
Lemma multiple4 ka : (3<=ka)%nat ->
 exists b u, Bq ka=4*b /\ lin3e83_law.uK ka=4*u.
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)).
 assert (P:forall n,2<=n -> 2^n=4*2^(n-2)).
 { intros n N. replace n with (2+(n-2)) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity. }
 unfold Bq,lin3e83_law.uK. cbv zeta. rewrite !p2_pow.
 rewrite (P (3*pK ka+7)),(P (2*pK ka+5)),(P (pK ka+2)) by lia.
 exists (15*2^(3*pK ka+7-2)+3*2^(2*pK ka+5-2)-2^(pK ka+2-2)),(4^(Z.of_nat ka-1)).
 split;[ring|]. replace (Z.of_nat ka) with (1+(Z.of_nat ka-1)) at 1 by lia.
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
