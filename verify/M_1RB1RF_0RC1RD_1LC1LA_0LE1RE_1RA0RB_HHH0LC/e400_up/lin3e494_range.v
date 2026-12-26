From BusyCoq Require Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e36_resK lin3e89_climb lin3e89_pop lin3e83_law lin3e92_inv lin3e92_crossz lin3e484_both lin3e484_pre lin3e9_unit lin3s3_fdesc lin3e486_wipe lin3e115_e2 lin3e486_align lin3e115_entry lin3e92_wok lin3e220_front lin3e493_land.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fits_strip ka : 6<=ka -> fitsK ka (12*ka+4).
Proof.
 intro K. pose proof (pK_big ka ltac:(lia)).
 pose proof (Nat.Div0.mul_div_le ka 2). unfold fitsK,i0K,PbK,pK in *. lia.
Qed.
Lemma strip_start ka i : 6<=ka -> i+2<=12*ka ->
 (3<=amount ka i)%Z /\ forall l r,
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J. destruct (le_dec (i+2) (2*ka)) as [I|I].
 { split;[exact (proj1 (amount_full ka i K I))|intros;apply wipe_next;lia]. }
 assert (H:3<=ka) by lia.
 set (b0:=i-i0K ka). set (a:=b0+2).
 assert (E0:i=i0K ka+b0) by (unfold b0,i0K;pose proof (Nat.Div0.mul_div_le ka 2);lia).
 assert (Eq:i+2=i0K ka+a) by (unfold a;lia).
 set (nn:=12*ka+4). pose proof (fits_strip ka K) as F. fold nn in F.
 assert (A:a+2<=nn) by (unfold nn;lia).
 pose proof (tok1_ge ka _ H F b0 ltac:(unfold a in A;lia)) as L.
 pose proof (aligned_amount ka b0 nn H F ltac:(unfold a in A;lia)) as T0.
 rewrite <-E0 in L,T0. split;[lia|]. intros l r.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & B & T).
 destruct (early_data ka (i+2) 2 K ltac:(lia) ltac:(lia)) as (_ & [R _] & C & _).
 assert (Y:i+2=i6K ka b0) by exact Eq.
 assert (V:valOK ka (i+2) 2) by (unfold valOK,hS;destruct (Nat.odd ka);lia).
 rewrite Y in V,C,R.
 destruct (first_gap ka nn b0 H F ltac:(unfold a in A;lia) V C) as (g & G & M).
 change (i6K ka b0) with (i0K ka+a) in R,M.
 change (i4K ka b0) with (i0K ka+b0) in G. rewrite <-E0 in G.
 rewrite Eq. set (v:=Z.to_nat (amount ka i)).
 assert (D:(3<=v /\ Z.of_nat v=amount ka i)%nat) by (unfold v;lia).
 assert (GG:(Z.of_nat (v-2)=Z.of_nat g+roomK ka a)%Z) by (unfold a;lia).
 intros Ktop W0 r0 HK HW HR.
 pose proof (pop_arr ka nn a l Ktop W0 r0 (v-2) g (mk6 *> r) H F A
   HK HW HR GG) as Path.
 rewrite Es,En in Path.
 replace (2*P0K ka+3) with (S (PK ka)) in Path by (unfold PK;lia).
 replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) in Path by lia.
 replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) in Path by lia.
 pose proof (flevel_bOf (S (PK ka)) s (N.of_nat g) ltac:(unfold PK;lia)
    ltac:(fold a in M;lia)) as Step.
 pose proof (proj2 (flevel_spec (S (PK ka)) t1 s (N.of_nat g) (bOf (S (PK ka)) s) l (N.to_nat n) (mk6 *> r)
   (or_intror eq_refl) ltac:(unfold PK;lia) W Step)) as Run.
 replace (S (PK ka)-1) with (PK ka) in Run by lia.
 rewrite Nat2N.id in Run. eapply progress_evstep_trans;[exact Path|].
 unfold before_child. rewrite (aligned_amount ka a nn H F A),<-T.
 replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
 replace (N.to_nat (N.of_nat g-bOf (S (PK ka)) s)) with (Z.to_nat (remT ka (i0K ka+a) 2)) in Run
   by (fold a in M;lia).
 exact Run.
Qed.
