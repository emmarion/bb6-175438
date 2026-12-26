From BusyCoq Require Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e38_lvk lin3e36_resK lin3e360_gap lin3e89_e83 lin3e89_climb lin3e89_pop lin3e484_form lin3e89_tokj lin3e83_law lin3e92_inv lin3e484_tag lin3e484_both lin3e484_pre lin3e9_unit lin3s3_fdesc lin3e486_wipe lin3e486_back lin3e485_pair lin3e115_e2 lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma amount_full ka i : (6<=ka)%nat -> (i+2<=2*ka)%nat ->
 3<=amount ka i /\ 15*amount ka i=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J. assert (H:(3<=ka)%nat) by lia.
 destruct (le_dec (S i) (i0K ka)) as [A|A].
 - destruct (pre_amount ka i H A) as (E & B).
   rewrite E in *. split;[|exact (early_source ka i H A)].
   pose proof (PZ ka H). pose proof (lZ ka H).
   pose proof (lin3e38_lvk.p4_lin (S (baseE ka)) ltac:(unfold baseE;lia)) as M.
   rewrite <-p4_eq in M. unfold baseE in *. lia.
 - set (a:=(i-i0K ka)%nat).
   assert (E:i=(i0K ka+a)%nat) by (unfold a;lia).
   pose proof (fits_early ka ltac:(lia)) as F.
   rewrite E,(aligned_amount ka a _ H F ltac:(lia)).
   pose proof (tok1_ge ka _ H F a ltac:(lia)).
   pose proof (tok1_45 ka _ H F a ltac:(lia)).
   destruct (arr_e83 ka a H) as (X & Y & _). lia.
Qed.
Lemma fee_full ka i :
 (6<=ka)%nat -> (i+2<=2*ka)%nat ->
 15*remT ka (i+2) 2=15*(amount ka i-2-room_at ka (i+2))-fee15 ka (i+2).
Proof.
 intros K J. assert (H:(3<=ka)%nat) by lia.
 assert (I:(2<=i+2<=2*ka)%nat) by lia.
 pose proof (proj1 (rem_amount ka (i+2) K I)) as D.
 pose proof (proj2 (amount_full ka i K J)).
 destruct (all_indices ka (i+2) H) as (A & _ & T).
 pose proof (tok2_alg ka i ltac:(lia)) as U.
 replace (S (S i)) with (i+2)%nat in U by lia. rewrite KR_val in D by exact H. lia.
Qed.
Local Open Scope nat_scope.
Theorem aligned_wipe ka i a nn l r :
 6<=ka -> i+2<=2*ka -> i+2=i0K ka+a -> fitsK ka nn -> a+2<=nn ->
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J Eq F A. assert (H:3<=ka) by lia.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & B & T).
 pose proof (fee_full ka i K J) as E.
 assert (I:2<=i+2<=2*ka) by lia.
 pose proof (proj2 (rem_amount ka (i+2) K I)) as (R & _).
 rewrite Eq in E,R |- *.
 change (15*remT ka (i0K ka+a) 2=
    15*(amount ka i-2-roomK ka a)-bA15 ka a)%Z in E.
 pose proof (proj1 (amount_full ka i K J)) as L.
 set (v:=Z.to_nat (amount ka i)).
 assert (D:(3<=v /\ Z.of_nat v=amount ka i)%nat) by (unfold v;lia).
 set (b:=bOf (S (PK ka)) s).
 set (g:=(N.to_nat b+Z.to_nat (remT ka (i0K ka+a) 2))%nat).
 assert (G:(Z.of_nat (v-2)=Z.of_nat g+roomK ka a)%Z) by (unfold g,b;lia).
 intros Ktop W0 r0 HK HW HR.
 pose proof (pop_arr ka nn a l Ktop W0 r0 (v-2) g (mk6 *> r) H F A
   HK HW HR G) as Path.
 rewrite Es,En in Path.
 replace (2*P0K ka+3) with (S (PK ka)) in Path by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Path by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) in Path by lia.
 pose proof (flevel_bOf (S (PK ka)) s (N.of_nat g) ltac:(unfold PK;lia)
    ltac:(unfold g,b;lia)) as Step.
 pose proof (proj2 (flevel_spec (S (PK ka)) t1 s (N.of_nat g) b l (N.to_nat n) (mk6 *> r)
   (or_intror eq_refl) ltac:(unfold PK;lia) W Step)) as Run.
 replace (S (PK ka)-1) with (PK ka) in Run by lia.
 rewrite Nat2N.id in Run. eapply progress_evstep_trans;[exact Path|].
 unfold before_child. rewrite (aligned_amount ka a nn H F A),<-T.
 replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
 replace (N.to_nat (N.of_nat g-b)) with (Z.to_nat (remT ka (i0K ka+a) 2)) in Run
   by (unfold g;lia).
 exact Run.
Qed.
Theorem wipe_next ka i l r :
 6<=ka -> i+2<=2*ka ->
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J. destruct (le_dec (i+3) (i0K ka)) as [B|B].
 - exact (pre_wipe ka i l r ltac:(lia) B).
 - exact (aligned_wipe ka i (i+2-i0K ka) _ l r K J ltac:(lia)
     (fits_early ka ltac:(lia)) ltac:(lia)).
Qed.
