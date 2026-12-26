From L3 Require lin3e116_abs lin3e136_gap lin3e17_val lin3e213_train lin3e214_end lin3e51_sweepv lin3e611_train lin3e692_band lin3e693_space lin3e82_word lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e213_train lin3e136_gap lin3e82_word lin3e17_val lin3e116_abs lin3e214_end lin3e51_sweepv.
Import ListNotations.
From L3 Require Import lin3e611_train lin3e692_band lin3e693_space lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 bres lin3k_phi.Lp.
Definition finalDrive e p J := 64*trv p (afterDebit e p J)+80.
Lemma gain_drive e p J :
 frozenScale e p -> driveBand e J ->
 p4 (S (S (p+e)))+12*Z.of_nat (endSize (S e) p)<=finalDrive e p J.
Proof.
 intros F B.
 pose proof (proj2 (debit_bound _ _ F)).
 pose proof (p4_Lp p) as Q. rewrite fourS in Q.
 pose proof (scale_square p (proj1 F)) as L.
 pose proof (trv_formula p (afterDebit e p J)) as T.
 assert (U:3*p4 e<=4*afterDebit e p J).
 { unfold afterDebit,released. destruct B. pose proof (four_pos p). lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(pose proof (four_pos p);lia) U) as Y.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(pose proof (four_pos p);lia) H) as X.
 assert (L0:1000*(Z.of_nat p+1)<=p4 p) by (clear - L;nia).
 unfold finalDrive,endSize. rewrite !fourS,p4plus. destruct F.
 ring_simplify in Y. ring_simplify in X. ring_simplify in T. ring_simplify. lia.
Qed.
Lemma after_debit e p I : frozenScale e p -> driveBand e I ->
 vobj (awakeDrive e p I) (OA (dtsN p) 0)=Some (KV,[],endSize (S e) p,finalDrive e p I).
Proof.
 intros F E. destruct (release_bounds _ _ _ F E) as ([A _] & B).
 destruct F as (P & _). destruct p as [|[|p]];try lia.
 set (q:=S e).
 set (J:=afterDebit e (S (S p)) I) in *.
 assert (L:0<=lval [] q J).
 { unfold lval. cbn [hv]. pose proof (four_pos (S (S p))). lia. }
 assert (H:8*4^Z.of_nat (S p)<=15*lval [] (S q) (I1of J p)).
 { unfold lval. cbn [hv]. unfold I1of. rewrite <-!p4_eq.
   rewrite (fourS (S p)) in A. rewrite (fourS (S p)). pose proof (four_pos (S p)). lia. }
 pose proof (absorb_KE [] q J p true 0%N B L H) as F.
 change (vobj (KE,[],q,J) (OA (dtsN (S (S p))) 0)=
    Some (KV,[],(3+(S p+S q))%nat,64*trv (S p) (I1of J p)+80-Z.of_N 0)) in F.
 change (Z.of_N 0) with 0 in F. rewrite Z.sub_0_r in F. unfold endSize. replace (S (S p)+q)%nat with (S p+S q)%nat by lia.
 unfold finalDrive. fold J q.
 replace (trv (S (S p)) J) with (trv (S p) (I1of J p)).
 - exact F.
 - change (trv (S p) (I1of J p)=trv (S p) (4*J+6-2*4^Z.of_nat (S (S p)))).
   f_equal. unfold I1of. ring.
Qed.
