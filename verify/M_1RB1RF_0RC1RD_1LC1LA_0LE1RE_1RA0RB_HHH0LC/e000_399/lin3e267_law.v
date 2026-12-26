From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_wok lin3e38_lvl lin3e39_inst lin3e41_fin.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint target ka (j:nat) : Z :=
 match j with
 | O => 1280*(5*Z.of_N (lK ka)+2)
 | S i => 10*target ka i+40
 end.
Lemma sizes_grow ka i : (PL ka 2<=PL ka (S (S i)))%nat.
Proof.
 induction i as [|i IH];[apply Nat.le_refl|].
 rewrite (PL_S ka (S (S i))). unfold Pnx. lia.
Qed.
Lemma window_multiple ka h i :
 (3<=ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, 4^Z.of_nat (S (PL ka (S (S i))))=q*mZ h.
Proof.
 intros K H. unfold mZ.
 destruct (pow_divide ka K 4 (Z.of_nat (S h)) (Z.of_nat (S (PL ka (S (S i)))))
   ltac:(pose proof (sizes_grow ka i);lia)) as [q E]. exists q. exact E.
Qed.
Local Opaque PL AP c3z cT lK mZ.
Theorem small_target ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, yT ka (S i)=target ka i+q*mZ h.
Proof.
 intros K J H. induction i as [|i [q E]].
 - destruct (c3_form ka h K J) as [u U]. pose proof (land3_c3z ka K) as L.
   destruct (window_multiple ka h 0 K H) as [w W].
   change (4^Z.of_nat (S (PL ka 2))=w*mZ h) in W.
   exists (2*w-u). unfold yT. rewrite U. rewrite W in L.
   change (AP (PL ka 2)-(c3z ka-3)=2*(w*mZ h)+target ka 0) in L.
   rewrite Z.mul_sub_distr_r,<-Z.mul_assoc,(Z.mul_comm u). lia.
 - destruct (yT_next ka K (S i)) as [a B].
   destruct (window_multiple ka h i K H) as [w W].
   rewrite W,E in B. exists (10*q+w*a).
   rewrite B. cbn [target]. ring.
Qed.
Definition residue ka h i := cT ka (S i) mod mZ h.
Theorem small_residue ka h i :
 (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> (h<=PL ka 2)%nat ->
 exists q, AP (PL ka (S (S i))) - (residue ka h i-3) = target ka i+q*mZ h.
Proof.
 intros K J H. destruct (small_target ka h i K J H) as [q E].
 unfold yT in E. unfold residue. pose proof (mZ_pos h).
 pose proof (Z.div_mod (cT ka (S i)) (mZ h) ltac:(lia)) as D.
 exists (q+cT ka (S i)/mZ h). rewrite Z.mul_add_distr_r,(Z.mul_comm (_ / _)). lia.
Qed.
