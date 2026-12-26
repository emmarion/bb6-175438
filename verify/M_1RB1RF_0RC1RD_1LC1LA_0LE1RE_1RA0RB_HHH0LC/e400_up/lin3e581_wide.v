From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high lin3e581_low lin3e581_middle.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
