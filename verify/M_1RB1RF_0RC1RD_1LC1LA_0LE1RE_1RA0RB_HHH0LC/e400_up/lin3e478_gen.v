From Coq Require Import Arith ZArith NArith Lia List Bool.
From L3 Require Import lin3e83_law lin3e134_fast.
Import ListNotations.
From L3 Require Import lin3e478_ratio.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tag c p x a :=
 vSW c p (x+8*Z.of_nat (a+1)) (1021*1021^Z.of_nat a).
Lemma bracket_ent c p x a : bracket c x a ->
 entB c p x a (tag c p x a) (1021^Z.of_nat a)=true.
Proof.
 intros (X & A & B). unfold entB,tag.
 apply andb_true_iff. split.
 - apply andb_true_iff. split.
   + rewrite p2_pow. apply Z.ltb_lt. exact A.
   + apply negb_true_iff. apply Z.ltb_ge. rewrite p2_pow.
     change (limit x (a+1)<=7395*c*(1021*1021^Z.of_nat a)).
     rewrite lift_limit by lia. change (256^Z.of_nat 1) with 256.
     unfold price in B. lia.
 - destruct (vSW _ _ _ _);[apply Nat.eqb_refl|reflexivity].
Qed.
Definition entry c p x a := (a,tag c p x a,1021^Z.of_nat a).
Definition known c p x a l :=
 (1<=a)%nat /\ bracket c x a /\
 (exists tl,l=entry c p x a::tl) /\
 forall n, (a+2<=n)%nat -> chkW c p (x+8) n l=true.
Lemma add_entry c p x a l :
 known c p x a l ->
 let j:=(a+stride c x a)%nat in
 known c p (x+8) j (entry c p (x+8) j::l).
Proof.
 intros (A & B & (tl & ->) & H) j.
 pose proof (next_bracket _ _ _ B) as J. fold j in J.
 assert (Q:(a+4<=j<=a+5)%nat) by
   (unfold j,stride;destruct (_ <? _);lia).
 split;[lia|]. split;[exact J|]. split;[eexists;reflexivity|].
 intros n N. change (chkW c p (x+8+8) n (entry c p (x+8) j::entry c p x a::tl)=true).
 specialize (H (j+1)%nat ltac:(lia)).
 unfold entry in *. cbn [chkW] in H |- *.
 replace (x+8+8-8) with (x+8) by lia.
 rewrite H,bracket_ent by exact J. unfold roomb.
 repeat rewrite andb_true_iff. repeat split;try (apply Nat.leb_le;lia);try (apply Nat.ltb_lt;lia).
 - apply orb_true_iff. left. apply Nat.ltb_lt. lia.
 - apply Z.eqb_eq. rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Fixpoint final_count c x a k :=
 match k with
 | O => a
 | S t => final_count c (x+8) (a+stride c x a)%nat t
 end.
Theorem generate c p k : forall x a l, known c p x a l ->
 let out:=genR c p (x+8) k a (1021^Z.of_nat a) l in
 known c p (x+8*Z.of_nat k) (final_count c x a k) out.
Proof.
 induction k as [|k IH];intros x a l H out.
 - replace (x+8*Z.of_nat 0) with x by lia. exact H.
 - pose proof (add_entry _ _ _ _ _ H) as B.
   pose proof (next_bracket _ _ _ (proj1 (proj2 H))) as J.
   set (j:=(a+stride c x a)%nat) in *.
   assert (Q:(a<=j<a+8)%nat) by (unfold j,stride;destruct (_ <? _);lia).
   unfold out. cbn [genR final_count]. rewrite (choose _ _ _ J _ _ Q).
   replace (x+8*Z.of_nat (S k)) with (x+8+8*Z.of_nat k) by lia.
   exact (IH _ _ _ B).
Qed.
