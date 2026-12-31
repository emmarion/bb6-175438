(* 22 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e108_to_xv8_fall c4_to_e30_gen b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e112_to_e216_room
 e115_to_e211_gate e121_to_e202_path e12_to_e12_place e137_to_e293_walk e15_to_e17_bval e210_to_e690_price e26_to_e34_link e27_to_e38_up
 e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e83_to_e105_model
 e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require Import full_merge e40_to_e273_merge e772_bounds_to_bounds.
From L3 Require lin3e221_loop lin3e27_geo lin3e94_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e223_place.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3r13_psi lin3e35_kap lin3e20_zone lin3e212_merge lin3e216_room lin3e218_return lin3e12_place
 lin3e219_path lin3e9_unit lin3e9_inv lin3e222_guard lin3e222_child lin3e221_loop lin3e38_sz lin3e16_turn lin3e93_sweep lin3d25_train lin3d28_dd.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperP ka := Pnx (PK ka).
Lemma upperSize ka : above ka = S (upperP ka).
Proof. unfold above,childWidth,upperP,Pnx. lia. Qed.
Lemma deep_upper n : (upperP (level n)+5<=depth n)%nat.
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _).
 unfold lin3e197_dash.wide in E. rewrite depth_formula. unfold upperP,Pnx,PK,level. lia.
Qed.
Definition upperCost p s :=
 Z.of_N (bOf (S p) s)+(8*Z.of_N (LpN p)-3*Z.of_nat p-4).
Lemma expense_limit p s : RegSz p -> (s<=2*LpN (S p))%N ->
 0<=8*Z.of_N (LpN p)-3*Z.of_nat p-4 /\ upperCost p s<=48*p4 p.
Proof.
 intros K S1. pose proof (proj1 K).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as A.
 pose proof (L_A p K) as L. rewrite <-p4_eq in A,L.
 pose proof (lin3e17_law.LpN_Z (S p)) as R. rewrite <-p4_eq,!fourS in R.
 unfold upperCost. rewrite (bOf_psi _ _ S1), (cQ_R p K),(psiO_R p K).
 unfold psi. lia.
Qed.
Definition gapUpper p s G := Z.to_nat (Z.of_nat G-upperCost p s).
Lemma enough_upper p s G z :
 RegSz p -> (s<=2*LpN (S p))%N -> (p+5<=z)%nat -> p4 z<=2*Z.of_nat G ->
 let y:=gapUpper p s G in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat G-upperCost p s /\
 Places p s (N.of_nat G) (N.of_nat y).
Proof.
 intros K S1 Q T y. destruct (expense_limit p s K S1) as (U & C).
 pose proof (compare_p4 (S (S (S (S (S p))))) z ltac:(lia)) as Y.
 rewrite !fourS in Y. pose proof (four_pos z).
 assert (E:Z.of_nat y=Z.of_nat G-upperCost p s) by (unfold y,gapUpper;lia).
 split;[lia|]. split;[exact E|].
 unfold upperCost in E. split;[exact S1|].
 rewrite (UK_R p K). lia.
Qed.
Definition bigToken s n := (6+3*s+n)%N.
Definition upperWalk ka l Xs X y r :=
 let p:=upperP ka in
 walkS l (X::Xs) (N.of_nat (6*Lp p+2)) (train Long p y r).
Theorem place_upper ka l Xs s n g e r z :
 (3<=ka)%nat -> (s<=2*LpN (above ka))%N -> (upperP ka+5<=z)%nat ->
 p4 z<=2*Z.of_nat (afterChild ka g e) ->
 let y:=gapUpper (upperP ka) s (afterChild ka g e) in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g e)-upperCost (upperP ka) s /\
 ascent ka l Xs s n g e r -[tm]->+ upperWalk ka l Xs (bigToken s n) y r.
Proof.
 intros K S1 D G y. rewrite upperSize in S1.
 pose proof (regP2 ka K) as H. fold (upperP ka) in H.
 destruct (enough_upper _ _ _ _ H S1 D G) as (Y & B & P).
 split;[exact Y|]. split;[exact B|].
 pose proof (proj1 H) as T.
 pose proof (e12_place (upperP ka) s n _ _ (ls l (btoks Xs)) r ltac:(lia) P) as R.
 rewrite !Nat2N.id, lin3d31_orbit.phiO_N in R.
 unfold ascent,upperWalk,walkS,train. rewrite upperSize,!Nat2N.id.
 cbn [btoks flat_map]. rewrite lin3w_wipe.ls_append. unfold bigToken.
 replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
 exact R.
Qed.
End lin3e223_place.

Module lin3e221_next.
Import lin3e83_law lin3e92_inv lin3e221_full.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition smallIndex ka i j :=
 (4*Z.of_nat i+2*Z.of_nat j+2*Z.of_nat ka+15<=pK ka)%Z.
Lemma regular_index ka i t :
 3<=ka -> valOKh ka i (2+t) -> smallIndex ka i (2+t) -> mergeOK ka i t.
Proof.
 intros K V B.
 destruct (lin3e480_prices.price_bound ka i (2+t) K ltac:(lia) (valOKh_exp ka K _ _ V) B) as [C R].
 exact (conj (conj V C) R).
Qed.
End lin3e221_next.

Module lin3e222_pair.
Import lin3e35_cst lin3e213_pair lin3e92_inv lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e222_guard lin3e221_blocks lin3e221_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition produced ka i t :=
 lowerGap ka (i+4) (S t) (N.of_nat (5+countM ka (i+2) (S (2+t)))).
Local Opaque Z.of_nat N.of_nat.
(* This gap calculation includes the first cycle, t=0. *)
Lemma cycle_exact_at ka i t : 3<=ka -> expOK (i+2) (2+t) ->
 Z.of_nat (lowerGap ka (i+4) t (N.of_nat (5+countM ka (i+2) (2+t))))=cycleGap ka i (1+t).
Proof.
 intros K H.
 pose proof (rem_nonneg ka (i+2) (2+t) K H) as Y.
 pose proof (carry_funds _ _ _ K Y) as F.
 pose proof (rem_nonneg ka (i+4) (2+t) K ltac:(unfold expOK in *;lia)) as B.
 pose proof (KR_K ka K). unfold cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold lowerGap,countM.
 change (S (1+t)) with (2+t). pose proof (lin3e93_sweep.four_pos (lin3e35_kap.PK ka)) as F0. rewrite lin3e93_sweep.p4_eq in F0. pose proof (lin3e35_kap.LpN_lin (lin3e35_kap.PK ka)). unfold gainM in F |- *. lia.
Qed.
Lemma cycle_exact ka i t : 3<=ka -> expOK i (2+t) ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof. intros K H. exact (cycle_exact_at ka i (S t) K ltac:(unfold expOK in *;lia)). Qed.
Local Transparent Z.of_nat N.of_nat.
Definition olderGap ka g r := WOv (sizeM ka) *> [S0]^^g *> r.
End lin3e222_pair.

Module lin3e222_five.
Import lin3e213_pair lin3e216_room lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque afterChild.
Lemma pay_bound ka z g : 3<=ka -> S (S (sizeM ka))<=z ->
 (p4 z<=Z.of_nat g)%Z ->
 (ccUK ka+4*Z.of_nat (above ka)+4<=Z.of_nat g /\
  forall e, Z.of_N e<=4*Z.of_nat (above ka)+4 -> p4 z<=2*Z.of_nat (afterChild ka g e))%Z.
Proof.
 intros K T Z0.
 destruct (gap_child ka z g K ltac:(lia) Z0) as (C & R).
 split;[exact C|]. intros e B. destruct (R e B) as (E & _).
 pose proof (ccU_K ka K) as X.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L.
 rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (compare_p4 _ _ T) as Y. rewrite !fourS in Y.
 fold (childWidth ka) in X,E.
 pose proof (lin3e38_lvk.p4_lin (sizeM ka) ltac:(unfold sizeM,lin3e20_zone.PEof,lin3e35_kap.PK;lia)) as M. rewrite <-p4_eq in M.
 assert (A:(Z.of_nat (above ka)=2*Z.of_nat (sizeM ka)+1)%Z) by (pose proof (proj1 (width_eq ka));unfold above;lia).
 clear - E X Y L Z0 A B M. lia.
Qed.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque sizeM childWidth.
End lin3e222_five.

Module lin3e223_cycle.
Import lin3e220_choice lin3e221_blocks lin3e221_full.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition gates ka i t :=
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\
 enables ka (i+4) (S t) /\ mergeOK ka (i+6) (S (S t)).
(* A merge is full as long as its price leaves the child its law. A paid
   merge is full, and only after a paid one is the next contact accepted. *)
Definition mergeFull ka i t := enables ka i t /\ lin3e220_merge.wide_band ka i (2+t).
Definition fullGates ka i t :=
 enables ka i t /\ mergeFull ka (i+2) (S t) /\
 enables ka (i+4) (S t) /\ mergeFull ka (i+6) (S (S t)).
Lemma gates_full ka i t : gates ka i t -> fullGates ka i t.
Proof.
 intros (A & (B & F) & C & D & E).
 exact (conj (proj1 A) (conj (conj B (lin3e220_merge.band_wide _ _ _ F)) (conj C (conj D (lin3e220_merge.band_wide _ _ _ E))))).
Qed.
Definition cycleRear ka i t W := residueM ka (i+2) (S (2+t)) W.
Definition fourMore k := S (S (S (S k))).
End lin3e223_cycle.

Module lin3e223_token.
Import lin3r13_psi lin3e35_kap lin3e20_zone lin3e213_pair lin3e16_child lin3e27_law lin3e222_guard lin3e222_child lin3e222_values lin3e223_place
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sizes_upper ka :
 upperP ka=(sizeM ka+sizeM ka)%nat /\ (childWidth ka+2)%nat=S (sizeM ka).
Proof. unfold upperP,sizeM,Pnx,PEof,childWidth. lia. Qed.
Lemma width_large ka : 100*Z.of_nat (sizeM ka)<=p4 (sizeM ka).
Proof.
  rewrite p4_eq. apply lin3e38_lvk.p4_lin. unfold sizeM,PEof,PK. lia.
Qed.
(* The slack in the sharp test is the leading term of the returned token.
   A single unit already pays for all lower-order terms. *)
Lemma token_slack ka i j w s m e : childNumbers ka i j w s m e ->
 let a:=p4 (sizeM ka) in
 8*a*(44*a-15*childTest ka i j w)-4*a<=15*Z.of_N (bigToken s m).
Proof.
 intros (_ & Fe & E & _) a. pose proof (width_large ka) as A.
 assert (Q:5<=Z.of_nat (sizeM ka)) by (unfold sizeM,PEof,PK;lia).
 unfold childPsi15,CD in E. fold (childWidth ka) in E.
 unfold FF in E. rewrite (proj2 (sizes_upper ka)),<-p4_eq,fourS in E.
 replace (Z.of_nat (childWidth ka)) with (Z.of_nat (sizeM ka)-1) in E
   by (pose proof (proj1 (width_eq ka));lia).
 unfold childTest. rewrite <- (proj2 (width_eq ka)).
 change (8*a*(44*a-15*(psiIn ka i j-(Z.of_nat w-4)+(4*Z.of_nat (sizeM ka)+8)))-4*a<=15*Z.of_N (bigToken s m)).
 fold a in E,A. unfold psi in E. unfold bigToken.
 assert (B:Z.of_nat (above ka)=2*Z.of_nat (sizeM ka)+1) by (pose proof (proj1 (width_eq ka));unfold above;lia).
 lia.
Qed.
Theorem upper_from_bound ka i j w s m e :
 2*childTest ka i j w<=lin3e37_lean.m5K ka -> childNumbers ka i j w s m e ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m).
Proof.
 intros B N. rewrite (proj1 (sizes_upper ka)),p4plus.
 rewrite <- (proj2 (width_eq ka)),<-p4_eq in B.
 pose proof (token_slack _ _ _ _ _ _ _ N) as T. cbv zeta in T.
 set (a:=p4 (sizeM ka)) in *. pose proof (four_pos (sizeM ka)) as A. fold a in A.
 clear - B T A. clearbody a. pose proof (Z.mul_le_mono_nonneg_l _ _ (60*a) ltac:(lia) B). nia.
Qed.
End lin3e223_token.

Module lin3e223_lower.
Import lin3e223_place lin3d25_train lin3d28_dd.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition nextRear ka y r :=
 train Long (S (upperP ka)) y r.
End lin3e223_lower.

Module lin3e223_return.
Import lin3e221_place lin3e222_child lin3e223_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition upperRemainder ka s g e :=
 gapUpper (upperP ka) s (afterChild ka g e).
Definition upperReturn ka i t s m := lowerGap ka i t (bigToken s m).
End lin3e223_return.

Module lin3e223_eight.
Import lin3e223_return lin3e223_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition newGap ka i t s m := cycleRear ka i t (upperReturn ka i t s m).
End lin3e223_eight.

Module lin3e224_balance.
Import lin3e221_full lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_cyc lin3e35_hcr lin3e222_guard lin3e222_child lin3e222_values
 lin3e222_pair lin3e38_k2 lin3e32_scal.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperSlope ka :=
 2*FFK ka*(266863875*AvK ka-1046525) - 1021*AvK ka+4.
Definition upperBase ka x :=
 4+CONK ka+267911425*x+1050633*crK ka.
Definition upperBalance ka x x' :=
 upperBase ka x+upperSlope ka*(x'-x).
Definition fullR ka x := 1021*x+4*crK ka.
Definition placeR ka x := 256*fullR ka x+crK ka.
Definition childR ka x := 1021*placeR ka x+4*crK ka.
Definition deltaIn ka x :=
 AvK ka*childR ka x+PEK ka-
 ((AvK ka+1)*fullR ka x+OGK ka-4-KKv ka+4*placeR ka x-UKKv ka-4).
Definition outputPsi ka x := CDK ka-30*FFK ka*deltaIn ka x.
Definition outputMass ka x :=
 3*((AvK ka+1)*childR ka x+OGK ka-3-deltaIn ka x)+
 2*FFK ka+12*PczK ka+55.
Definition outputGap ka x X :=
 X-2-4-KKv ka+4*x-UKKv ka-4-
 (AvK ka*fullR ka x+PEK ka-psiE0K ka)-cOvK ka-ccUK ka.
Local Opaque Z.of_nat N.of_nat.
Lemma affine_balance ka x y X :
 (3<=ka)%nat ->
 15*(X-6)=outputPsi ka x+5*outputMass ka x ->
 15*upperBalance ka x y=
 15*outputGap ka y X-outputPsi ka y+15*psiO0K ka-15*uEcQK ka.
Proof.
 intros K E. replace (15*outputGap ka y X) with
  (15*(X-6)+15*outputGap ka y 6) by (unfold outputGap;lia).
 rewrite E. unfold upperBalance,upperBase,upperSlope,CONa,outputGap,outputMass,
 outputPsi,deltaIn,childR,placeR,fullR.
 rewrite (FF_Lf ka K). ring.
Qed.
Local Transparent Z.of_nat N.of_nat.
Lemma three_direct ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 let j:=(2+t)%nat in let x:=remT ka i j in
 remT ka (i+2) (S j)=fullR ka x /\ remT ka (i+4) (S j)=placeR ka x /\
 remT ka (i+6) (S (S j))=childR ka x.
Proof.
 intros K H j x.
 assert (E:expOK i j) by (unfold j,expOK,valOKh in *;lia).
 assert (A:remT ka (i+2) (S j)=fullR ka x).
 { unfold fullR,x. rewrite <- reOf_val. symmetry. apply (remT_re ka K);[unfold j;lia|exact E]. }
 assert (B:remT ka (i+4) (S j)=placeR ka x).
 { replace (i+4)%nat with (i+2+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold j,expOK in *;lia).
   rewrite A. unfold placeR. reflexivity. }
 split;[exact A|]. split;[exact B|].
 replace (i+6)%nat with (i+4+2)%nat by lia.
 rewrite <- (remT_re ka K) by (unfold j,expOK in *;lia).
 rewrite B,reOf_val. unfold childR. reflexivity.
Qed.
Lemma merge_exp ka i t : mergeOK ka i t -> expOK i (2+t).
Proof. intros ((H & _) & _). unfold expOK,valOKh in *. lia. Qed.
Lemma normalized_at ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\ childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H j x w. pose proof (cycle_exact ka i t K H) as W.
 destruct (three_direct _ _ _ K H) as (B & C & D). unfold cycleGap in W.
 fold j w x in W,B,C,D. rewrite B,C in W. unfold childPsi15,childMass3,psiIn,gainM. rewrite W,D.
 split;[reflexivity|]. unfold outputMass,deltaIn,childWidth. rewrite (Z.sub_sub_distr _ (AvK ka*childR ka x+PEK ka)). reflexivity.
Qed.
End lin3e224_balance.

Module lin3e224_class.
Import lin3e26_step lin3e92_crossz lin3e94_reg lin3e37_lean lin3e92_inv lin3e33_lean lin3e38_cyc lin3e35_hcr lin3e38_k2 lin3e32_scal lin3e224_balance
 lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition balanced ka x := upperBalance ka x (T4 (crK ka) x).
Definition magnify ka := 267911425*(267911425+255*267911425*upperSlope ka).
Lemma step_delta c x : T4 c x - x=267911425*vv c x.
Proof. unfold T4. rewrite !reOf_val. unfold vv. ring. Qed.
Lemma cycle_shift ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 remT ka (i+8) (2+S (S t))=T4 (crK ka) (remT ka i (2+t)).
Proof.
 intros K V.
 replace (2+t)%nat with (S t+1)%nat by lia.
 replace (2+S (S t))%nat with (S t+3)%nat by lia.
 symmetry. apply (T4_C ka K);[lia|unfold valOKh,expOK in *;lia].
Qed.
Lemma factor_balance ka x :
 vL lam2 (kap2K ka) (balanced ka x)=magnify ka*vv (crK ka) x.
Proof.
 unfold vL. rewrite Z.add_comm, Z.mul_comm.
 pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka)
   (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka)
   (balanced ka x)) as H.
 fold (kap2K ka) in H. rewrite Z.mul_comm. rewrite H.
 unfold balanced,upperBalance,upperBase,magnify. rewrite step_delta.
 unfold vv. generalize (CONK ka),(crK ka),(upperSlope ka). intros C c a. ring.
Qed.
End lin3e224_class.

Module lin3e224_rear.
Import lin3e221_place lin3e35_cst lin3e35_kap lin3e20_zone lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e222_values lin3e222_pair lin3e16_turn
 lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e224_class lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma rear_at ka i t X : (3<=ka)%nat -> expOK i (2+t) ->
 wide_band ka (i+2) (2+S t) -> 3*p4 (upperP ka)<=Z.of_N X ->
 let W:=lowerGap ka i t X in let g:=cycleRear ka i t W in
 forall e, Z.of_N e<=4*Z.of_nat (above ka)+4 ->
 Z.of_nat (afterChild ka g e)+Z.of_N e=outputGap ka (remT ka i (2+t)) (Z.of_N X)+4.
Proof.
 intros K H A U W g e0 Fe. destruct (lower_room ka i t X (upperP ka) K H ltac:(unfold upperP,Pnx;lia) U) as (_ & L).
 destruct (three_direct _ _ _ K H) as (B & _).
 assert (Q:(S (S (sizeM ka))<=upperP ka)%nat) by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (ample_guard ka (i+2) (S t) W _ K A Q L) as (O & Y). destruct (gap_child ka (upperP ka) g K ltac:(lia) Y) as (_ & Z0). rewrite (proj1 (Z0 e0 Fe)).
 assert (W0:Z.of_nat W=Z.of_N X-2-4-KKv ka+4*remT ka i (2+t)-UKKv ka).
 { rewrite (KR_K ka K),(UK_K ka K). pose proof (compare_p4 1 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as H0.
   change (4<=p4 (upperP ka)) in H0. unfold W,lowerGap in L |- *. clear - L H0. lia. }
 unfold overOK in O. change (signedM ka (i+2) (S (2+t)) W+Z.of_nat (cOv (sizeM ka))<=0) in O.
 assert (V:Z.of_nat g= -signedM ka (i+2) (S (2+t)) W-Z.of_nat (cOv (sizeM ka))).
 { unfold g,cycleRear,residueM,remain. clear - O. lia. }
 rewrite V. unfold signedM,billM,lin3e212_merge.debit. rewrite W0,B.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)).
 unfold outputGap. rewrite (cOvPE_K ka K). lia.
Qed.
Definition settledAt ka i t s m e :=
 childNumbers ka (i+6) (S (S (2+t))) (produced ka i t) s m e.
Definition carryData ka i t s m := exists e,settledAt ka i t s m e.
(* The two values read from a child are determined by its incoming
   remainder. The width test is needed only for the next placement. *)
Lemma data_at ka i t s m e : (3<=ka)%nat -> expOK i (2+t) -> settledAt ka i t s m e ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*(Z.of_N (bOf (above ka) s)+Z.of_N e)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka+60.
Proof.
 intros K H (U & _ & T & V) x X.
 destruct (normalized_at _ _ _ K H) as (P & M). rewrite P in T. rewrite M in V.
 split.
 - unfold X,bigToken,x. unfold lin3r13_psi.psi in T. clear - T V. lia.
 - unfold x. rewrite (bOf_psi _ _ U). revert T. unfold above,childWidth. lia.
Qed.
Lemma token_at ka i t s m :
 (3<=ka)%nat -> expOK i (2+t) -> lin3e115_entry.bandR ka (i+6) (2+S (S t))=true ->
 carryData ka i t s m -> 3*p4 (upperP ka)<=Z.of_N (bigToken s m).
Proof.
 intros K E B [e C].
 destruct (lin3e492_band.narrow_test ka i (2+t) _ K ltac:(lia) E B (cycle_exact ka i t K E)) as (L & U).
 refine (upper_from_bound _ _ _ _ _ _ _ _ C). lia.
Qed.
Lemma carry_token ka i t s m :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m).
Proof.
 intros K (A & _ & _ & D). exact (token_at ka i t s m K (merge_exp _ _ _ A) (proj2 D)).
Qed.
Theorem balance_at ka i t s m u v f :
 (3<=ka)%nat -> expOK i (2+t) ->
 lin3e220_merge.wide_band ka (i+8+2) (2+S (S (S t))) ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m) ->
 carryData ka i t s m -> settledAt ka (i+8) (S (S t)) u v f ->
 Z.of_nat (afterChild ka (newGap ka (i+8) (S (S t)) s m) f)-Z.of_N (bOf (above ka) u)=
 balanced ka (remT ka i (2+t)).
Proof.
 intros K H F L [e A] C.
 assert (J:expOK (i+8) (2+S (S t))) by (unfold expOK in *;lia).
 pose proof (proj1 (data_at _ _ _ _ _ _ K H A)) as X.
 pose proof (proj2 (data_at _ _ _ _ _ _ K J C)) as U.
 pose proof (affine_balance ka _ (remT ka (i+8) (2+S (S t))) _ K X) as E.
 unfold balanced,newGap,upperReturn.
 rewrite <- (cycle_shift ka i t K H). pose proof (rear_at _ _ _ _ K J F L f (proj1 (proj2 C))) as R. cbv zeta in R. clear - U E R. lia.
Qed.
End lin3e224_rear.

Module lin3e227_relay.
Import lin3e92_inv lin3e9_unit lin3e222_child lin3e223_cycle lin3e223_eight lin3e224_class lin3e224_rear.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition balanceAt ka i t := balanced ka (remT ka i (2+t)).
Definition nextEight i := i+8.
Definition twoExtra t := S (S t).
Lemma relay_guard ka i t s m u x f :
 3<=ka -> gates ka i t ->
 lin3e220_merge.wide_band ka (nextEight i+2) (2+S (twoExtra t)) ->
 carryData ka i t s m -> settledAt ka (nextEight i) (twoExtra t) u x f ->
 let g:=newGap ka (nextEight i) (twoExtra t) s m in
 (Z.of_nat (afterChild ka g f)-Z.of_N (bOf (above ka) u)=balanceAt ka i t)%Z.
Proof.
 intros K H F A B.
 exact (balance_at ka i t s m u x f K (lin3e224_balance.merge_exp _ _ _ (proj1 H)) F
   (carry_token _ _ _ _ _ K H A) A B).
Qed.
End lin3e227_relay.

Module lin3e224_margin.
Import lin3e26_step lin3e94_reg lin3e92_inv lin3e35_hcr lin3e221_next.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Z.of_nat N.of_nat.
Lemma far_index ka i j n :
 (3<=ka)%nat -> expOK i j ->
 vv (crK ka) (remT ka (i+2*n) j)=256^Z.of_nat n*vv (crK ka) (remT ka i j).
Proof.
 intros K E. induction n as [|n IH].
 - rewrite Nat.add_0_r. change (256^Z.of_nat 0) with 1. ring.
 - replace (i+2*S n)%nat with (i+2*n+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold expOK in *;lia).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc,<-IH.
   unfold vv. ring.
Qed.
Local Transparent Z.of_nat N.of_nat.
(* The last of the four merges at (i,t) fits. *)
Definition margin ka i t := smallIndex ka (i+6) (4+t).
End lin3e224_margin.

Module lin3e224_guard.
Import lin3e35_kap lin3e20_zone lin3e223_place.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma raised_power ka :
 4^Z.of_nat (upperP ka)=65536*(4^Z.of_nat (PK ka))^4.
Proof.
 unfold upperP,Pnx. replace (Z.of_nat (4*PK ka+8)) with (8+Z.of_nat (PK ka)*4) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
End lin3e224_guard.

Module lin3e224_cross.
Import lin3t_round lin3b1_jump lin3r19_jump lin3e20_zone lin3e212_merge lin3e27_merge lin3e20_asc lin3e9_unit lin3e223_place lin3e38_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition bigSix ka := (6*lin3b1_jump.LpN (upperP ka))%N.
Definition qHigh ka := (2*S (upperP ka)+2)%nat.
Definition highPaid ka d rho m c :=
 let P:=upperP ka in
 (rho<LpN (qHigh ka))%N /\
 Z.of_N (demand P rho)+Z.of_N c=lin3e212_merge.debit P d+4 /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*d+OGc (S P) (KR P).
Import lin3e40_lvg lin3e525_pass.
(* With no preceding gaps the merge returns exactly the initial
   token. This covers both the first crossing and later singletons. *)
Lemma single {P h c lam lo M} r s n G :
 LvG P h c lam lo M -> tested P lo M r [] ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 let L:=(6*lin3b1_jump.LpN P)%N in
 exists a b Ge rho m k,
 Crosses P s n G [L] [bigToken s n] a b Ge /\
 merges P a b Ge rho m k /\ costData P r rho m k.
Proof.
 intros D T S0 Eq L.
 destruct D as ((Reg & _) & _ & Low & _ & Cap). destruct (wide_bounds P Reg) as (Top & _).
 pose proof (Z.pow_nonneg 4 (Z.of_nat P)). pose proof (proj1 Reg) as HP.
 destruct (tested_cross P lo M r [] L Reg ltac:(lia) T (six_long P ltac:(lia))) as (Cr & _ & _ & Band & _).
 change (last (lin3e34_tr.newL P r []) 0) with r in Band. rewrite <-Eq in Cr.
 destruct (lin3e40_cross.crossU_last P [] L s n G ltac:(lia) S0 Cr) as (Bs & a & b & Ge & X & Data & Labels).
 cbv zeta in Data,Labels. rewrite Eq in Data,Labels. unfold L in Data.
 destruct (full_merge.full_merge P r Ge a b Reg Data ltac:(unfold lin3e772_index.chargeAt;lia)) as (rho & m & k & Y & C).
 apply (f_equal (@rev Z)) in Labels. rewrite <-map_rev,rev_involutive in Labels.
 destruct Bs as [|d [|f tl]];try discriminate.
 injection Labels as V. apply N2Z.inj in V. subst d.
 exists a,b,Ge,rho,m,k. exact (conj X (conj Y C)).
Qed.
Theorem high_cross ka h c s n G :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 lo2K ka<=d -> 0<=D02K ka+4*d<=4^Z.of_nat (upperP ka) -> d mod lin3e9_inv.mZ h=c ->
 lin3e108_end.window (upperP ka) h c ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 Ge rho m k,
 Crosses P s n G [L] [bigToken s n] s1 n1 Ge /\
 merges P s1 n1 Ge rho m k /\
 highPaid ka d rho m k.
Proof.
 intros K T d B Band C Wo P L.
 pose proof (lin3e40_reg.LvG_R P h c lin3e27_geo.lam2 (lin3e104_cst.szPL ka 1 K) ltac:(unfold lin3e27_geo.lam2;lia) Wo) as H.
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[lia|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 pose proof (lin3e522_pattern.class_tests P d H V C) as Land.
 assert (Paid:tested P (lo2K ka) (M2K ka) d []).
 { split;[constructor|]. constructor;[exact (conj V Land)|constructor]. }
 destruct (single d s n G H Paid T eq_refl) as (s1 & n1 & Ge & rho & m & k & X & M & O & Y).
 exists s1,n1,Ge,rho,m,k. split;[exact X|]. split;[exact M|].
 pose proof (proj1 M) as I. split;[replace (qHigh ka) with (PEof P) by (clear;unfold PEof,qHigh,P;lia);exact I|]. split;[|exact O].
 unfold demand,lin3e212_merge.debit. fold P.
 rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
 rewrite N.sub_diag. lia.
Qed.
End lin3e224_cross.

Module lin3e225_short.
Import lin3e20_zone lin3e213_pair lin3e216_five lin3e217_train lin3e218_return lin3e221_loop lin3e223_place lin3e224_cross.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperDebt ka d y :=
 lin3e212_merge.debit (upperP ka) d+4-Z.of_nat y.
Lemma high_eq ka : qHigh ka=PEof (upperP ka).
Proof. unfold qHigh,PEof. lia. Qed.
Lemma far_scales n :
 (depth n+7<=qHigh (level n))%nat.
Proof.
 destruct (older_sizes n) as (H & _). unfold depth,height in *.
 unfold qHigh,level,upperP,Pnx,sizeM,PEof,countT,lin3e209_supply.tsize,lin3e35_kap.PK in *. lia.
Qed.
Definition upperMass ka := lin3e220_merge.mergedMass (upperP ka).
End lin3e225_short.

Module lin3e227_upper.
Import lin3e223_place lin3e34_tr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition zone ka st := lin3e38_up.zoneOf (upperP ka) (Some st) [].
Definition startL G : lst := ([],G,None,None).
Notation tollL := lin3d27_death.tollL.
End lin3e227_upper.

Module lin3e261_birth.
Import lin3e41_tow lin3e34_tr lin3e227_upper.
Local Open Scope Z_scope.
Definition seedRoom e u :=
 0<=u /\ MRof (dP e) (dM e)+4<=u-tollL (dP e).
Definition seedRow e u : lst :=
 ([],(6*lin3b1_jump.LpN (dP e))%N,Some (Z.to_N (u-tollL (dP e))),None).
Local Opaque MRof tollL seedRow.
End lin3e261_birth.

Module lin3e297_threshold.
Import lin3e9_unit lin3e239_charge lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast lin3e34_tr lin3e93_sweep.
Local Open Scope Z_scope.
Lemma costs_positive P : RegSz P -> 0<=KR P /\ 0<=tollL P.
Proof.
 intro R. destruct (lin3e38_lvk.costs_R P R) as (K & U & _). exact (conj K U).
Qed.
Lemma merge_floor P M : RegA P -> 0<=M -> 200*p4 (P+P)<=MRof P M.
Proof.
 intros [R [C _]] U. unfold MRof. rewrite (psiE0_R P R C),p4plus,p4_eq.
 pose proof (proj1 (charge_limits _ R)).
 lia.
Qed.
End lin3e297_threshold.

Module lin3e228_capacity.
Import lin3e26_step lin3e33_lean lin3e35_hcr lin3e38_k2 lin3e27_geo lin3e224_class.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma affine_next ka x :
 balanced ka (T4 (crK ka) x) = lam2*balanced ka x+kap2K ka.
Proof.
 apply (proj2 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _)).
 rewrite !factor_balance.
 replace (vv (crK ka) (T4 (crK ka) x)) with (lam2*vv (crK ka) x).
 - ring.
 - pose proof (step_delta (crK ka) x) as E. unfold vv,lam2 in *. lia.
Qed.
End lin3e228_capacity.

Module lin3e308_gate.
Import lin3e83_law lin3e134_tok lin3e221_blocks lin3e221_full lin3e92_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition amount ka i t := Yq ka i (2+t)%nat.
Lemma merge_amount ka i t : (3<=ka)%nat -> valOKh ka i (2+t) ->
 (mergeOK ka i t <-> 160*amount ka i t < 2^pK ka).
Proof.
 intros K V. pose proof (valOKh_exp ka K _ _ V) as E.
 unfold mergeOK, enables, amount.
 rewrite (cross_Y ka K i (2+t) E), (lin3e480_prices.bandR_Y ka i (2+t) K E).
 split; [tauto|intro L; split; [split; [exact V|lia]|exact L]].
Qed.
Lemma amount_next ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) (S t) = 1021 * amount ka i t.
Proof.
 intros K E. unfold amount. replace (2+S t)%nat with (S (2+t)) by lia.
 exact (Yq_next ka K i (2+t) ltac:(lia) E).
Qed.
Lemma amount_two ka i t : expOK i (2+t) ->
 amount ka (i+2) t = 256 * amount ka i t.
Proof. intros E. apply lin3e105_model.Yq_shift. exact E. Qed.
End lin3e308_gate.
