(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e121_to_e202_path e206_to_e618_low d0_to_e18_cycle e112_to_e216_room e15_to_e17_bval e17_to_e54_endl e210_to_e690_price
 e221_to_e308_gate e33_to_e509_amount e37_to_e127_toti e450_to_xw2_fold e83_to_e105_model e89_to_e493_accept.
From L3 Require lin3e105_skel lin3e123_chk lin3e35_kap lin3e93_sweep lin3h94_tail.
Unset Lia Cache. Unset Nia Cache.

Module lin3v08_bill.
(* The two prices need just the enabled gates, independently of which
   test or cutoff ended the scan. *)
Import lin3e221_place lin3e35_kap lin3e223_place lin3e105_skel lin3e221_blocks lin3e51_wakef lin3e220_choice lin3e93_sweep lin3e223_cycle
 lin3e224_rear lin3v04_gain.
Local Open Scope Z_scope.
Local Opaque p4.
Definition fullPrice k (g cr:N) :=
 let p:=(2*PK k+3)%nat in
 rN g=3%nat /\ Z.of_N g<=64*p4 (upperP k) /\ charge p p (bneed p) cr /\
 p4 (upperP k)<=Z.of_N (cr-bneed p)<=64*p4 (upperP k) /\ rN (cr-bneed p)=3%nat.
Theorem full_price k i t j d s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 enables k j d -> enables k (j+2) (S d) ->
 fullPrice k (N.of_nat (countM k (j+2) (2+S d)+3))
   (N.of_nat (cycleRear k j d (lowerGap k j d (bigToken s m)))).
Proof.
 intros K G C One Two.
 destruct (gain_res _ _ _ K Two) as (D & _ & U).
 destruct (lin3f16_price.rear_price_at _ _ _ _ _ _ _ K G C One Two)
   as ((B & T) & R).
 exact (conj D (conj U (conj B (conj T R)))).
Qed.
End lin3v08_bill.

Module lin3xs8_full.
(* What a full turn, paid or not, leaves in the register. *)
Import lin3e223_place lin3e35_kap lin3e213_pair lin3e222_guard lin3e222_values lin3e223_token lin3e93_sweep lin3e216_room lin3e20_zone.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma token_floor ka i j w s m e : 15*childTest ka i j w<44*4^Z.of_nat (2*S (PK ka)+2) -> childNumbers ka i j w s m e ->
 9*4^Z.of_nat (PK ka)+20<=Z.of_N (bigToken s m).
Proof.
 intros B N. pose proof (token_slack _ _ _ _ _ _ _ N) as T.
 rewrite <- (proj2 (width_eq ka)),<-p4_eq in B. cbv zeta in T.
 pose proof (compare_p4 (S (S (S (PK ka)))) (sizeM ka) ltac:(unfold sizeM,PEof;lia)) as R.
 rewrite !fourS,p4_eq in R.
 pose proof (width_large ka) as A.
 assert (Q:5<=Z.of_nat (sizeM ka)) by (unfold sizeM,PEof,PK;lia).
 clear - T B R A Q. set (a:=p4 (sizeM ka)) in *.
 assert (H:1<=44*a-15*childTest ka i j w) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (8*a) ltac:(lia) H).
 lia.
Qed.
Theorem token_room k i t s m : (3<=k)%nat -> lin3e223_cycle.fullGates k i t -> lin3e224_rear.carryData k i t s m ->
 let g:=(bigToken s m-2)%N in
 (lin3e37_lean.L6K k<=g)%N /\ Z.of_N g<=64*p4 (upperP k) /\ lin3e105_skel.rN g=3%nat.
Proof.
 intros K F H g. pose proof H as [e N]. destruct (lin3e308_test.full_paid k i t K F) as (A & B). destruct F as (_ & _ & C & _ & D). pose proof (lin3e224_balance.merge_exp _ _ _ A) as E.
 pose proof (token_floor _ _ _ _ _ _ _ (proj2 (lin3e492_band.wide_test k i (2+t) _ K ltac:(lia) E D (lin3e222_pair.cycle_exact k i t K E))) N) as Wide.
 unfold lin3e220_merge.wide_band in D.
 destruct (lin3f16_price.child_price _ _ _ _ _ K A B C H ltac:(lia)) as (U & R & _).
 pose proof (four_pos (upperP k)) as Y. split;[|split;[lia|]].
 - pose proof (lin3e17_law.LpN_Z (PK k)) as Lp. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Lp by lia.
   pose proof (Z.pow_nonneg 4 (Z.of_nat (PK k)) ltac:(lia)). unfold g. lia.
 - unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. unfold g. rewrite N2Z.inj_sub by lia. exact R.
Qed.
End lin3xs8_full.

Module lin3xe0_num.
(* The powers of 4 at PK and P0K in a = 2^pK k: 4^PK = 16 a^4, 4^P0K = a^2 (p4PK, p4P0), for every level. *)
Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e93_sweep.
Local Open Scope Z_scope.
Section Num.
Variable k : nat.
Hypothesis K7 : (3<=k)%nat.
Notation a := (2^pK k).
Lemma a_big : 1048576<=a /\ 64*pK k<=a.
Proof.
 pose proof (pK_big k) as P.
 split;[change 1048576 with (2^20);apply Z.pow_le_mono_r;lia|].
 replace (pK k) with (6+(pK k-6)) at 2 by lia. rewrite Z.pow_add_r by lia. change (2^6) with 64.
 assert (Q:pK k-20<=2^(pK k-20)) by (apply Z.lt_le_incl,Z.pow_gt_lin_r;lia).
 replace (pK k-6) with (14+(pK k-20)) by lia. rewrite Z.pow_add_r by lia. change (2^14) with 16384. lia.
Qed.
Lemma four_pow n : Z.of_nat n=2*pK k+0 -> 4^Z.of_nat n=a*a*a*a.
Proof.
 intro E. rewrite E. change 4 with (2^2). rewrite <-Z.pow_mul_r by (unfold pK;lia). rewrite <-!Z.pow_add_r by (unfold pK;lia). f_equal. ring.
Qed.
Lemma p4PK : p4 (PK k)=16*(a*a*a*a).
Proof. rewrite p4_eq. replace (Z.of_nat (PK k)) with (Z.of_nat (2+2*P0K k)) by (unfold PK;lia). rewrite Nat2Z.inj_add,Z.pow_add_r by lia. rewrite (four_pow (2*P0K k)) by (unfold pK;lia). reflexivity. Qed.
Lemma p4P0 : p4 (P0K k)=a*a.
Proof. rewrite lin3e123_chk.p4_powz. rewrite <-Z.pow_add_r by (unfold pK;lia). f_equal. unfold pK. lia. Qed.

End Num.
End lin3xe0_num.
