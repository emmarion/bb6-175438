From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e213_train lin3e401_scale lin3k_phi lin3e136_gap lin3e82_word lin3e17_val lin3e401_first lin3e605_wake lin3e116_abs lin3e51_sweepv lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition residueValue q p I := wakeValue q I-Z.of_nat (6*Lp p).
Definition endValue q p I := 64*trv p (residueValue q p I)+80.
Definition endSize (q p:nat) := (3+(p+q))%nat.
Local Opaque bres p4 Lp.
Lemma start_bound q p I : enoughV q p I ->
 56*p4 p<=residueValue q p I /\ (bres (residueValue q p I)<3)%nat.
Proof.
 intros (_ & _ & A). destruct (bres_spec I) as (a & E & B).
 destruct (bres_spec (residueValue q p I)) as (c & C & D).
 pose proof (p4_Lp p) as P. rewrite (fourS (S p)),(fourS p),(fourS q) in A. rewrite fourS in P.
 assert (W:wakeValue q I=2*(a+Z.of_nat (bres I)+1+p4 q)).
 { unfold wakeValue. lia. }
 split.
 - unfold residueValue. rewrite W. lia.
 - remember (bres (residueValue q p I)) as r. unfold residueValue in C. rewrite W in C. lia.
Qed.
Lemma after_wake q p I : far_scale q p -> enoughV q p I ->
 vobj (wakeState q p I) (OA (dtsN p) 0)=Some (KV,[],endSize q p,endValue q p I).
Proof.
 intros (P & _ & _) E. destruct p as [|[|p]];try lia.
 destruct (start_bound _ _ _ E) as [A B].
 set (J:=residueValue q (S (S p)) I) in *.
 assert (L:0<=lval [] q J).
 { unfold lval. cbn [hv]. pose proof (four_pos (S (S p))). lia. }
 assert (H:8*4^Z.of_nat (S p)<=15*lval [] (S q) (I1of J p)).
 { unfold lval. cbn [hv]. unfold I1of. rewrite <-!p4_eq.
   rewrite fourS in A. rewrite (fourS (S p)). pose proof (four_pos (S p)). lia. }
 pose proof (absorb_KE [] q J p true 0%N B L H) as F.
 change (vobj (KE,[],q,J) (OA (dtsN (S (S p))) 0)=
    Some (KV,[],(3+(S p+S q))%nat,64*trv (S p) (I1of J p)+80-Z.of_N 0)) in F.
 change (Z.of_N 0) with 0 in F. rewrite Z.sub_0_r in F. unfold endSize. replace (S (S p)+q)%nat with (S p+S q)%nat by lia.
 unfold endValue. fold J.
 replace (trv (S (S p)) J) with (trv (S p) (I1of J p)).
 - exact F.
 - change (trv (S p) (I1of J p)=trv (S p) (4*J+6-2*4^Z.of_nat (S (S p)))).
   f_equal. unfold I1of. ring.
Qed.
