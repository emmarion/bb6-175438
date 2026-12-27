(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import d40_to_r20_jumpc e267_to_e581_range e269_to_e581_low e35_to_e36_word.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e581_middle.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e581_low.
Lemma companion_bound a d x v r :
 companion a d -> 0<x -> 88<v ->
 9*x-(40*a-9*d)=r*v -> v<=9*x+88.
Proof.
 intros W X B E. destruct W as [[-> ->]|[[-> ->]|[-> ->]]];
 destruct (Z.lt_trichotomy r 0) as [L|[L|L]];nia.
Qed.
Local Opaque target powZ mZ.
Lemma medium_clear ka i a d j :
 (3<=ka)%nat -> companion a d -> (56<j<=4*i+20)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (k:=Nat.min i j). assert (P:(8<=k /\ k<=i /\ k<=j /\ j<=4*k+20)%nat)
   by (unfold k;lia).
 destruct (two_divides ka i k K ltac:(lia)) as [s E].
 destruct (mod_two k j ltac:(lia)) as [r R].
 pose proof (middle_bound k ltac:(lia)) as M.
 assert (V:powZ 2 (k+3)<=9*(n*mZ j-(a*target ka i+d))+88).
 { apply (companion_bound a d _ _ (9*n*r-a*s) W);[lia|lia|].
   rewrite R. replace ((9*n*r-a*s)*powZ 2 (k+3)) with
     (9*n*(r*powZ 2 (k+3))-a*(s*powZ 2 (k+3))) by ring.
   rewrite <-E. ring. }
 lia.
Qed.
End lin3e581_middle.

Module lin3e581_wide.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high lin3e581_low lin3e581_middle.
Lemma unit_three b i : b mod 3=1 -> powZ b i mod 3=1.
Proof.
 intro H. induction i as [|i IH];[reflexivity|].
 rewrite powZ_S,Z.mul_mod by lia. rewrite H,IH. reflexivity.
Qed.
Lemma uneven k i a d v : companion a d ->
 9*v<>19200*a*powZ 10 i*powZ 4 k.
Proof.
 intros W E.
 assert (B:3*v=6400*a*(powZ 10 i*powZ 4 k)) by (rewrite <-Z.mul_assoc in E;lia).
 apply (f_equal (fun x => x mod 3)) in B. cbv beta in B.
 rewrite Z.mul_comm, Z.mod_mul in B by lia.
 rewrite Z.mul_mod, (Z.mul_mod (powZ 10 i)) in B by lia.
 rewrite !unit_three in B by reflexivity.
 destruct W as [[-> _]|[[-> _]|[-> _]]];discriminate.
Qed.
Local Opaque target powZ.
Lemma large_clear ka i a d j :
 (3<=ka)%nat -> companion a d -> (4*i+20<j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (e:=(j-(2*i+8))%nat).
 destruct (powZ_div 4 ka e ltac:(unfold e;lia)) as [r R].
 destruct (powZ_div 4 (S j) e ltac:(unfold e;lia)) as [q B].
 change (mZ j=q*powZ 4 e) in B.
 pose proof (target_value ka i K) as D.
 set (x:=n*mZ j-(a*target ka i+d)).
 set (t:=9*n*q-19200*a*powZ 10 i*r).
 assert (E:9*x + 3880*a*powZ 10 i-40*a+9*d=t*powZ 4 e).
 { unfold x,t. rewrite B.
   replace ((9*n*q-19200*a*powZ 10 i*r)*powZ 4 e)
    with (9*n*(q*powZ 4 e)-a*(powZ 10 i*(19200*(r*powZ 4 e)+3880))+3880*a*powZ 10 i)
     by ring. rewrite <-R,<-D. ring. }
 pose proof (powZ_pos 10 i ltac:(lia)) as P.
 pose proof (wide_bound i j L) as Y. fold e in Y.
 assert (T:t<>0).
 { intro A. apply (uneven ka i a d (n*mZ j) W).
   rewrite B,R. replace (9*(n*(q*powZ 4 e))) with ((9*n*q)*powZ 4 e) by ring.
   unfold t in A. rewrite (proj1 (Z.sub_move_0_r _ _) A). ring. }
 assert (A: -62080*powZ 10 i-88<=t*powZ 4 e /\
              t*powZ 4 e<=9*x+62080*powZ 10 i+88).
 { destruct W as [[-> ->]|[[-> ->]|[-> ->]]];unfold x in *;lia. }
 destruct (Z.lt_trichotomy t 0) as [D0|[D0|D0]];[|contradiction|].
 - pose proof (Z.mul_le_mono_nonneg_r t (-1) (powZ 4 e) ltac:(lia) ltac:(lia)). lia.
 - pose proof (Z.mul_le_mono_nonneg_r 1 t (powZ 4 e) ltac:(lia) ltac:(lia)). unfold x in *. lia.
Qed.
Theorem companion_clear k i a d j :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (1<=j<=k+2*i+8)%nat ->
 clearance (a*target k i+d) j.
Proof.
 intros K I0 W H.
 destruct (le_dec j 56) as [J|J];[exact (small_clear k i a d j K I0 W ltac:(lia))|].
 destruct (le_dec j (4*i+20)) as [B|B].
 - exact (medium_clear k i a d j ltac:(lia) W ltac:(lia)).
 - exact (large_clear k i a d j ltac:(lia) W ltac:(lia)).
Qed.
End lin3e581_wide.

Module lin3e581_words.
Import lin3e9_inv lin3e267_law lin3e269_low lin3e581_low lin3s7_blk lin3r20_jumpc lin3e35_mwin lin3e269_suffix lin3e270_range lin3e581_wide
 lin3e581_range.
Lemma shifted_clear a d k i X h q :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (h<=k+2*i+8)%nat ->
 Z.of_N X=a*target k i+d+q*mZ h -> okW (lowW X h).
Proof.
 intros K I0 W L E.
 assert (C:forall j,(1<=j<=h)%nat -> clearance (Z.of_N X) j).
 { intros j J. rewrite E. destruct (width_div j h ltac:(lia)) as [b B].
   intros n H. rewrite B,Z.mul_assoc in H |- *.
   pose proof (companion_clear k i a d j K I0 W ltac:(lia) (n-q*b)).
   rewrite Z.mul_sub_distr_r in H0. lia. }
 destruct (safe_word X h C) as (s & R & _).
 apply okb_ok. eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact R.
Qed.
Local Opaque target childN.
Lemma bill_words k i y :
 (6<=k)%nat -> (2<=i)%nat -> Z.of_N y=bill k i ->
 let h:=childH k i in let M:=(4^N.of_nat (S h))%N in let a:=(M-(2*y+2))%N in
 okW (lowW (y+5) h) /\ okW (lowW a h) /\ okW (lowW (a-4) h).
Proof.
 intros K I0 E h M a. destruct (bill_size k i y ltac:(lia) E) as (_ & _ & _ & L & U).
 fold h M in U. assert (H:(h<=k+2*i+8)%nat) by (unfold h,childH,span;lia).
 assert (R:Z.of_N M=mZ h) by apply powN.
 assert (A:Z.of_N a=Z.of_N M-(2*Z.of_N y+2)).
 { unfold a. rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add,N2Z.inj_mul. reflexivity. }
 unfold bill in E. split.
 - apply (shifted_clear 5 24 k i _ _ 0 K I0 ltac:(unfold companion;auto) H). lia.
 - split.
   + apply (shifted_clear (-10) (-40) k i _ _ 1 K I0 ltac:(unfold companion;auto) H). lia.
   + apply (shifted_clear (-10) (-44) k i _ _ 1 K I0 ltac:(unfold companion;auto) H). lia.
Qed.
End lin3e581_words.
