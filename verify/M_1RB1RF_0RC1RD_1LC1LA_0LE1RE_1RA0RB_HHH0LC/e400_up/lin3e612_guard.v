From L3 Require lin3e116_abs lin3e136_gap lin3e17_val lin3e213_train lin3e401_first lin3e401_scale lin3e51_sweepv lin3e611_train lin3e612_bound lin3e612_contact lin3e612_large lin3e82_word lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e136_gap lin3e82_word lin3e17_val lin3e116_abs lin3e213_train lin3e401_scale lin3e401_first lin3e51_sweepv lin3e93_sweep lin3e612_contact lin3e612_bound lin3e611_train lin3e612_large.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 bres lin3k_phi.Lp.
Lemma waiting_bound q p I : (64<=p)%nat -> far_scale q (S p) -> enoughV q (S p) I ->
 56*p4 p<=waiting q p I /\ 16*Z.of_nat q+26<=p4 p.
Proof.
 intros P (_ & Q & _) (_ & _ & H). pose proof (p4_Lp p) as A.
 pose proof (mvn_margin q p P Q) as B.
 rewrite (fourS (S (S p))),(fourS (S p)),(fourS p),(fourS q) in H.
 rewrite fourS in A. unfold waiting. split;lia.
Qed.
Lemma after_one q p I : (64<=p)%nat -> far_scale q (S p) -> enoughV q (S p) I ->
 vobj (KE,[],q,waiting q p I) (OA (dtsN p) 0)=Some (KV,[],endSize q p,(64*trv p (waiting q p I)+80)).
Proof.
 intros P A E. pose proof (waiting_bound _ _ _ P A E) as [U Y].
 destruct p as [|[|p]];try lia.
 set (J:=waiting q (S (S p)) I) in *.
 assert (L:4*Z.of_nat q+8<=lval [] q J) by (unfold lval;cbn [hv];lia).
 assert (H:8*4^Z.of_nat (S p)<=15*lval [] (S q) (I1of J p)).
 { unfold lval. cbn [hv]. unfold I1of. rewrite <-!p4_eq.
   rewrite fourS in U. rewrite (fourS (S p)). pose proof (four_pos (S p)). lia. }
 pose proof (absorb_large [] q J p true 0%N ltac:(rewrite <-p4_eq;lia) L H) as F.
 change (vobj (KE,[],q,J) (OA (dtsN (S (S p))) 0)=
    Some (KV,[],(3+(S p+S q))%nat,64*trv (S p) (I1of J p)+80-Z.of_N 0)) in F.
 change (Z.of_N 0) with 0 in F. rewrite Z.sub_0_r in F. unfold endSize. replace (S (S p)+q)%nat with (S p+S q)%nat by lia.
 replace (trv (S (S p)) J) with (trv (S p) (I1of J p)).
 - exact F.
 - change (trv (S p) (I1of J p)=trv (S p) (4*J+6-2*4^Z.of_nat (S (S p)))).
   f_equal. unfold I1of. ring.
Qed.
