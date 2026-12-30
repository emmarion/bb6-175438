(* 26 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room
 e115_to_e211_gate e121_to_e202_path e12_to_e12_place e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e210_to_e690_price
 e21_to_e196_balance e26_to_e34_link e27_to_e38_up e28_to_e28_merge e33_to_e509_amount e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin
 e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e94_to_e134_era e9_to_e16_pi
 r2_to_r6_sym r_to_t_count s_frame_to_shed.
From L3 Require lin3e221_loop.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e223_place.
Import lin3e17_val lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3r13_psi lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e212_merge
 lin3e201_apply lin3e216_room lin3e218_return lin3e12_place lin3s3_ret lin3e219_path lin3e9_unit lin3e9_inv lin3e222_guard lin3e222_child
 lin3e221_loop lin3e38_sz lin3e16_turn lin3e93_sweep.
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
 unfold upperCost. rewrite (bOf_psi _ _ S1), uE_zero,(cQ_R p K),(psiO_R p K).
 unfold psi. lia.
Qed.
Definition gapUpper p s G := Z.to_nat (Z.of_nat G-upperCost p s).
Lemma enough_upper p s G z :
 RegSz p -> (s<=2*LpN (S p))%N -> (p+5<=z)%nat -> p4 z<=2*Z.of_nat G ->
 let y:=gapUpper p s G in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat G-upperCost p s /\
 placeB p s (N.of_nat G)=Some (N.of_nat y).
Proof.
 intros K S1 Q T y. destruct (expense_limit p s K S1) as (U & C).
 pose proof (compare_p4 (S (S (S (S (S p))))) z ltac:(lia)) as Y.
 rewrite !fourS in Y. pose proof (four_pos z).
 assert (E:Z.of_nat y=Z.of_nat G-upperCost p s) by (unfold y,gapUpper;lia).
 split;[lia|]. split;[exact E|].
 unfold upperCost in E. unfold placeB.
 rewrite (proj2 (N.leb_le _ _) S1),(proj2 (N.leb_le (bOf (S p) s) (N.of_nat G)) ltac:(lia)).
 cbn [andb]. cbv zeta. rewrite (UoN_R p K),(KdC_R p K).
 rewrite (proj2 (Z.leb_le _ _)) by lia. f_equal. lia.
Qed.
Definition bigToken s n := (6+3*s+n)%N.
Definition upperWalk ka l Xs X y r :=
 let p:=upperP ka in
 walkS l (X::Xs) (N.of_nat (6*Lp p+2)) (trainS p (N.of_nat y) r).
Theorem place_upper ka l Xs s n g r z :
 (3<=ka)%nat -> (s<=2*LpN (above ka))%N -> (upperP ka+5<=z)%nat ->
 p4 z<=2*Z.of_nat (afterChild ka g) ->
 let y:=gapUpper (upperP ka) s (afterChild ka g) in
 p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s /\
 ascent ka l Xs s n g r -[tm]->+ upperWalk ka l Xs (bigToken s n) y r.
Proof.
 intros K S1 D G y. rewrite upperSize in S1.
 pose proof (regP2 ka K) as H. fold (upperP ka) in H.
 destruct (enough_upper _ _ _ _ H S1 D G) as (Y & B & P).
 split;[exact Y|]. split;[exact B|].
 pose proof (proj1 H) as T.
 pose proof (e12_placeB (upperP ka) s n _ _ (ls l (btoks Xs)) r ltac:(lia) P) as R.
 rewrite !Nat2N.id, dts_train, lin3d31_orbit.phiO_N in R by lia.
 unfold ascent,upperWalk,walkS,trainS. rewrite upperSize,!Nat2N.id.
 cbn [btoks flat_map]. rewrite ls_app3. unfold bigToken.
 replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
 exact R.
Qed.
End lin3e223_place.

Module lin3e221_next.
Import lin3e36_res lin3e36_resK lin3e115_entry lin3e92_crossz lin3e83_law lin3e94_reg lin3e92_inv lin3e221_full.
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
Import lin3e35_cst lin3r_rules lin3e35_kap lin3e212_merge lin3e213_pair lin3e115_entry lin3e92_crossz lin3e92_inv lin3e35_size lin3e220_merge lin3m2_ahalf
 lin3e220_choice lin3e222_guard lin3e221_blocks lin3e221_place lin3e221_full.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition produced ka i t :=
 gapAfter ka (i+4) (S t) (countM ka (i+2) (S (2+t))).
Local Opaque Z.of_nat N.of_nat.
(* This gap calculation includes the first cycle, t=0. *)
Lemma cycle_exact_at ka i t : 3<=ka -> expOK (i+2) (2+t) ->
 Z.of_nat (gapAfter ka (i+4) t (countM ka (i+2) (2+t)))=cycleGap ka i (1+t).
Proof.
 intros K H.
 pose proof (rem_nonneg ka (i+2) (2+t) K ltac:(lia) H) as Y.
 pose proof (carry_funds _ _ _ K Y) as F.
 pose proof (rem_nonneg ka (i+4) (2+t) K ltac:(lia) ltac:(unfold expOK in *;lia)) as B.
 destruct (can_place ka (i+4) t _ F B) as (_ & E).
 unfold cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold countM,expense,fixedCost in E. unfold countM.
 change (S (1+t)) with (2+t). unfold gainM in F,E |- *. lia.
Qed.
Lemma cycle_exact ka i t : 3<=ka -> expOK i (2+t) ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof. intros K H. exact (cycle_exact_at ka i (S t) K ltac:(unfold expOK in *;lia)). Qed.
Local Transparent Z.of_nat N.of_nat.
Lemma next_test ka i t :
 3<=ka -> mergeOK ka i t -> mergeOK ka (i+6) (S (S t)) ->
 childOK ka (i+6) (S (S (2+t))) (produced ka i t).
Proof.
 intros K ((V & C) & _) (_ & B).
 apply lin3e703_bound.extended_test;[exact K|lia|exact V|exact C| |apply cycle_exact;unfold valOK,expOK in *;lia].
 replace (S (S (2+t))) with (2+S (S t)) by lia. unfold bandR in B. apply Z.leb_le in B.
 change (12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t))<=4^Z.of_nat (PK ka))%Z in B.
 change (12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t))<=20*4^Z.of_nat (PK ka))%Z. lia.
Qed.
Definition olderGap ka g r := WOv (sizeM ka) *> [S0]^^g *> r.
End lin3e222_pair.

Module lin3e222_five.
Import lin3e213_train lin3e36_res lin3e213_pair lin3e216_room lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque afterChild.
Lemma pay_bound ka z g : 3<=ka -> S (S (sizeM ka))<=z ->
 (p4 z<=Z.of_nat g)%Z ->
 (ccUK ka<=Z.of_nat g)%Z /\ (p4 z<=2*Z.of_nat (afterChild ka g))%Z.
Proof.
 intros K T Z0.
 destruct (gap_child ka z g K ltac:(lia) Z0) as (C & E & R).
 split;[exact C|].
 pose proof (ccU_K ka K) as X.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L.
 rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (compare_p4 _ _ T) as Y. rewrite !fourS in Y.
 fold (childWidth ka) in X,E. clear - E X Y L Z0. lia.
Qed.
Import String.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque sizeM childWidth.
End lin3e222_five.

Module lin3e223_cycle.
Import lin3r_rules lin3e36_res lin3e220_choice lin3e221_blocks lin3e221_full.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition gates ka i t :=
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\
 enables ka (i+4) (S t) /\ mergeOK ka (i+6) (S (S t)).
Definition cycleRear ka i t W := residueM ka (i+2) (S (2+t)) W.
Definition fourMore k := S (S (S (S k))).
End lin3e223_cycle.

Module lin3e223_token.
Import lin3e35_cst lin3b1_jump lin3r13_psi lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e214_end lin3e216_room lin3e92_crossz
 lin3e83_law lin3e92_inv lin3e16_child lin3e27_law lin3e222_guard lin3e222_child lin3e221_blocks lin3e222_values lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sizes_upper ka :
 upperP ka=(sizeM ka+sizeM ka)%nat /\ (childWidth ka+2)%nat=S (sizeM ka).
Proof. unfold upperP,sizeM,Pnx,PEof,childWidth. lia. Qed.
Lemma width_large ka : (3<=ka)%nat -> 100*Z.of_nat (sizeM ka)<=p4 (sizeM ka).
Proof.
 intro K. rewrite p4_eq. apply lin3e38_lvk.p4_lin. unfold sizeM,PEof,PK. lia.
Qed.
(* The slack in the sharp test is the leading term of the returned token.
   A single unit already pays for all lower-order terms. *)
Lemma token_slack ka i j w s m : (3<=ka)%nat -> childNumbers ka i j w s m ->
 let a:=p4 (sizeM ka) in
 8*a*(44*a-15*childTest ka i j w)-2*a<=15*Z.of_N (bigToken s m).
Proof.
 intros K (_ & E & _) a. pose proof (width_large ka K) as A.
 assert (Q:5<=Z.of_nat (sizeM ka)) by (unfold sizeM,PEof,PK;lia).
 unfold childPsi15,CD in E. fold (childWidth ka) in E.
 unfold FF in E. rewrite (proj2 (sizes_upper ka)),<-p4_eq,fourS in E.
 replace (Z.of_nat (childWidth ka)) with (Z.of_nat (sizeM ka)-1) in E
   by (pose proof (proj1 (width_eq ka));lia).
 unfold childTest. rewrite <- (proj2 (width_eq ka)).
 change (8*a*(44*a-15*(psiIn ka i j-(Z.of_nat w-4)+(4*Z.of_nat (sizeM ka)+8)))-2*a<=15*Z.of_N (bigToken s m)).
 fold a in E,A. unfold psi in E. unfold bigToken.
 clear - E Q A. clearbody a.
 replace (8*a*(44*a-15*(psiIn ka i j-(Z.of_nat w-4)+(4*Z.of_nat (sizeM ka)+8))))
   with (15*(3*Z.of_N s-Z.of_nat (cellsFN (FO (above ka) lin3t_round.tE) s))+
     120*(Z.of_nat (sizeM ka)+2)+127) by (rewrite E;ring).
 lia.
Qed.
Theorem upper_from_bound ka i j w s m :
 (3<=ka)%nat -> 2*childTest ka i j w<=lin3e37_lean.m5K ka -> childNumbers ka i j w s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m).
Proof.
 intros K B N. rewrite (proj1 (sizes_upper ka)),p4plus.
 rewrite <- (proj2 (width_eq ka)),<-p4_eq in B.
 pose proof (token_slack _ _ _ _ _ _ K N) as T. cbv zeta in T.
 set (a:=p4 (sizeM ka)) in *. pose proof (four_pos (sizeM ka)) as A. fold a in A.
 clear - B T A. clearbody a. pose proof (Z.mul_le_mono_nonneg_l _ _ (60*a) ltac:(lia) B). nia.
Qed.
Definition lowerGap ka i t X :=
 Z.to_nat (Z.of_N X+2-32*Z.of_N (LpN (PK ka))+12*Z.of_nat (PK ka)+4*remT ka i (2+t)).
Theorem lower_room ka i t X :
 (3<=ka)%nat -> expOK i (2+t) -> 3*p4 (upperP ka)<=Z.of_N X ->
 let w:=lowerGap ka i t X in
 (4098<=X)%N /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t).
Proof.
 intros K E Y w. pose proof (rem_nonneg ka i (2+t) K ltac:(lia) E) as T.
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) E) as D.
 rewrite (KR_K ka K) in D.
 pose proof (compare_p4 (S (S (S (PK ka)))) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 rewrite !fourS in U. pose proof (lin3e17_law.LpN_Z (PK ka)) as L.
 rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as G.
 change (4096<=p4 (upperP ka)) in G.
 unfold w,lowerGap. lia.
Qed.
End lin3e223_token.

Module lin3e223_lower.
Import lin3r_rules lin3k_phi lin3c3_marker lin3e212_merge lin3e223_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition nextRear ka y r :=
 mk6 *> [S0]^^(6*Lp (upperP ka)) *> trainS (upperP ka) (N.of_nat y) r.
End lin3e223_lower.

Module lin3e223_return.
Import lin3r_rules lin3e36_res lin3e222_child lin3e223_place lin3e223_token.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition upperRemainder ka s g :=
 gapUpper (upperP ka) s (afterChild ka g).
Definition upperReturn ka i t s m := lowerGap ka i t (bigToken s m).
End lin3e223_return.

Module lin3e223_eight.
Import lin3r_rules lin3e36_res lin3e223_return lin3e223_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition newGap ka i t s m := cycleRear ka i t (upperReturn ka i t s m).
End lin3e223_eight.

Module lin3e224_balance.
Import lin3e221_full lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_cyc lin3e35_hcr lin3e222_guard lin3e222_child lin3e222_values lin3e222_pair
 lin3e38_k2 lin3e32_scal.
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
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e92_crossz lin3e83_law lin3e94_reg lin3e37_lean lin3e92_inv lin3e9_inv lin3e33_lean
 lin3e38_cyc lin3e35_hcr lin3e223_cycle lin3e38_k2 lin3e39_inst lin3e32_scal lin3e224_balance Znumtheory Zpow_facts lin3e18_geo lin3e27_geo
 ListNotations.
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
Definition largeExp ka i t := 2*Z.of_nat (ka+5)+2<=4*Z.of_nat i-6-8*Z.of_nat t.
End lin3e224_class.

Module lin3e224_rear.
Import lin3e35_cst lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e222_values lin3e222_pair
 lin3e16_turn lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e224_class lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma rear_at ka i t X : (3<=ka)%nat -> expOK i (2+t) ->
 lin3e115_entry.bandR ka (i+2) (2+S t)=true -> 3*p4 (upperP ka)<=Z.of_N X ->
 let W:=lowerGap ka i t X in let g:=cycleRear ka i t W in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K H A U W g. destruct (lower_room ka i t X K H U) as (_ & L & _).
 destruct (three_direct _ _ _ K H) as (B & _).
 assert (Q:(S (sizeM ka)<=upperP ka)%nat) by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (ample_guard ka (i+2) (S t) W _ K A Q L) as (O & Y). destruct (gap_child ka (upperP ka) g K Q Y) as (_ & Z0 & _). rewrite Z0.
 assert (W0:Z.of_nat W=Z.of_N X-2-4-KKv ka+4*remT ka i (2+t)-UKKv ka).
 { rewrite (KR_K ka K),(UK_K ka K). pose proof (compare_p4 1 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as H0.
   change (4<=p4 (upperP ka)) in H0. unfold W,lowerGap in L |- *. clear - L H0. lia. }
 unfold overOK in O. change (signedM ka (i+2) (S (2+t)) W+Z.of_nat (cOv (sizeM ka))<=0) in O.
 assert (V:Z.of_nat g= -signedM ka (i+2) (S (2+t)) W-Z.of_nat (cOv (sizeM ka))).
 { unfold g,cycleRear,residueM,remain. clear - O. lia. }
 rewrite V. unfold signedM,billM,lin3e212_merge.debit. rewrite W0,B.
 change (PEof (PK ka)) with (sizeM ka). rewrite (proj2 (width_eq ka)).
 unfold outputGap. rewrite (cOvK_4 ka K),(cOvPE_K ka K). lia.
Qed.
Definition carryData ka i t s m :=
 childNumbers ka (i+6) (S (S (2+t))) (produced ka i t) s m.
(* The two values read from a child are determined by its incoming
   remainder. The width test is needed only for the next placement. *)
Lemma data_at ka i t s m : (3<=ka)%nat -> expOK i (2+t) -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K H (U & T & V) x X.
 destruct (normalized_at _ _ _ K H) as (P & M). rewrite P in T. rewrite M in V.
 split.
 - unfold X,bigToken,x. unfold lin3r13_psi.psi in T. clear - T V. lia.
 - unfold x. rewrite (bOf_psi _ _ U),<-T. unfold above,childWidth. lia.
Qed.
Lemma carry_token ka i t s m :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m).
Proof.
 intros K (A & _ & _ & D) C.
 exact (upper_from_bound _ _ _ _ _ _ K (proj1 (proj2 (next_test _ _ _ K A D))) C).
Qed.
Theorem balance_at ka i t s m u v :
 (3<=ka)%nat -> expOK i (2+t) ->
 lin3e115_entry.bandR ka (i+8+2) (2+S (S (S t)))=true ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m) ->
 carryData ka i t s m -> carryData ka (i+8) (S (S t)) u v ->
 Z.of_nat (afterChild ka (newGap ka (i+8) (S (S t)) s m))-Z.of_N (bOf (above ka) u)=
 balanced ka (remT ka i (2+t)).
Proof.
 intros K H F L A C.
 assert (J:expOK (i+8) (2+S (S t))) by (unfold expOK in *;lia).
 pose proof (proj1 (data_at _ _ _ _ _ K H A)) as X.
 pose proof (proj2 (data_at _ _ _ _ _ K J C)) as U.
 pose proof (affine_balance ka _ (remT ka (i+8) (2+S (S t))) _ K X) as E.
 unfold balanced,newGap,upperReturn.
 rewrite <- (cycle_shift ka i t K H),(rear_at _ _ _ _ K J F L). clear - U E. lia.
Qed.
End lin3e224_rear.

Module lin3e227_relay.
Import lin3r_rules lin3e36_res lin3e92_inv lin3e9_unit lin3e222_child lin3e223_cycle lin3e223_eight lin3e224_class lin3e224_rear.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition balanceAt ka i t := balanced ka (remT ka i (2+t)).
Definition nextEight i := i+8.
Definition twoExtra t := S (S t).
Lemma relay_guard ka i t s m u x :
 3<=ka -> gates ka i t ->
 lin3e115_entry.bandR ka (nextEight i+2) (2+S (twoExtra t))=true ->
 carryData ka i t s m -> carryData ka (nextEight i) (twoExtra t) u x ->
 let g:=newGap ka (nextEight i) (twoExtra t) s m in
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) u)=balanceAt ka i t)%Z.
Proof.
 intros K H F A B.
 exact (balance_at ka i t s m u x K (lin3e224_balance.merge_exp _ _ _ (proj1 H)) F
   (carry_token _ _ _ _ _ K H A) A B).
Qed.
End lin3e227_relay.

Module lin3e224_margin.
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e94_reg lin3e92_inv lin3e35_hcr lin3e221_next Znumtheory Zpow_facts lin3e18_geo ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Z.of_nat N.of_nat.
Lemma far_index ka i j n :
 (3<=ka)%nat -> (2<=j)%nat -> expOK i j ->
 vv (crK ka) (remT ka (i+2*n) j)=256^Z.of_nat n*vv (crK ka) (remT ka i j).
Proof.
 intros K J E. induction n as [|n IH].
 - rewrite Nat.add_0_r. change (256^Z.of_nat 0) with 1. ring.
 - replace (i+2*S n)%nat with (i+2*n+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold expOK in *;lia).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. rewrite <-Z.mul_assoc,<-IH.
   unfold vv. ring.
Qed.
Local Transparent Z.of_nat N.of_nat.
Definition margin ka i t := smallIndex ka (i+20) (2+t).
End lin3e224_margin.

Module lin3e224_guard.
Import lin3e213_train lin3e35_kap lin3e20_zone lin3e223_place lin3e38_k2 Znumtheory Zpow_facts lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma compact_con ka : (3<=ka)%nat ->
 4+CONK ka=18*Z.of_nat (PK ka)+17-64*4^Z.of_nat (PK ka).
Proof.
 intro K. rewrite (CON_K ka K). lia.
Qed.
Lemma raised_power ka :
 4^Z.of_nat (upperP ka)=65536*(4^Z.of_nat (PK ka))^4.
Proof.
 unfold upperP,Pnx. replace (Z.of_nat (4*PK ka+8)) with (8+Z.of_nat (PK ka)*4) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
End lin3e224_guard.

Module lin3e224_cross.
Import lin3e17_val lin3t_round lin3b1_jump lin3r19_jump lin3e20_zone lin3e212_merge lin3e27_merge lin3e20_asc lin3e9_unit lin3e223_place lin3e38_k2 Znumtheory
 Zpow_facts lin3e38_fin lin3e15_cross lin3e15_inst lin3e17_valb.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition bigSix ka := (6*lin3e0_fastphi.LpF (upperP ka))%N.
Definition qHigh ka := (2*S (upperP ka)+2)%nat.
Definition highPaid ka d rho m :=
 let P:=upperP ka in
 (rho<LpN (qHigh ka))%N /\
 Z.of_N (demand P rho)=lin3e212_merge.debit P d /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*d+OGc (S P) (KR P) true.
Import lin3r13_psi lin3e15_ucls lin3e40_lvg lin3e525_pass lin3e525_raw lin3e503_direct lin3e34_tr lin3e38_sz.
(* With no preceding gaps the merge returns exactly the initial
   token. This covers both the first crossing and later singletons. *)
Lemma single {cl P h c lam lo M k0 D0} r s n G :
 LvG cl P h c lam lo M k0 D0 -> (4<=P)%nat -> tested cl P lo M r [] ->
 merge_test P D0 r -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 let L:=(6*lin3e0_fastphi.LpF P)%N in let E:=(2*S P+2)%nat in
 exists a b rho m,
 Crosses P s n G [L] [bigToken s n] a b (L-ue cl) /\
 mergeB (S P) a b (L-ue cl) (dtsN P)=Some (E,rho,m) /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*r+PEc (S P) (KR P) true.
Proof.
 intros D K T W S0 Eq L E.
 destruct (proj2 (var_merged r [] D K T W) s n G S0 Eq) as (Bs & a & b & rho & m & X & Y & O & A & Labels).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Labels.
 apply (f_equal (@rev Z)) in Labels. rewrite <-map_rev,rev_involutive in Labels.
 destruct Bs as [|d [|f tl]];try discriminate.
 injection Labels as V. apply N2Z.inj in V. subst d.
 exists a,b,rho,m. exact (conj X (conj Y (conj O A))).
Qed.
Theorem high_cross ka h k c s n G :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 lo2K ka<=d -> 0<=D02K ka+4*d<=4^Z.of_nat (upperP ka) -> d mod lin3e9_inv.mZ h=c ->
 WokG (AP (upperP ka)) ucfz (upperP ka) h c=true -> lin3e28_merge.mwin false (upperP ka) k h (Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h))))=true ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d B Band C Wo Win P L.
 pose proof (lv2_window ka h k c K Wo Win) as H. fold (upperP ka) in H. fold P in H.
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[lia|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 destruct (lin3e522_pattern.class_tests P d H V C) as [Land Test].
 assert (Paid:tested ucfz P (lo2K ka) (M2K ka) d []).
 { split;[constructor|]. constructor;[exact (conj V Land)|constructor]. }
 assert (P4:(4<=P)%nat) by (pose proof (proj1 (regP2 ka K));unfold P,upperP;lia).
 destruct (single d s n G H P4 Paid Test T eq_refl) as (s1 & n1 & rho & m & X & M & O & Y).
 exists s1,n1,rho,m. split;[exact X|]. split;[exact M|].
 destruct (mergeB_ok (S P) s1 n1 _ _ _ rho m 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 split;[exact I|]. split;[|exact O].
 unfold demand,lin3e212_merge.debit. fold P.
 assert (Q:PEof P=(2*S P+2)%nat) by (clear;unfold PEof;lia).
 rewrite Q. rewrite (used_psi (FE (2*S P+2) tE) rho rho (or_introl eq_refl)
   ltac:(change (rho<=LpN (2*S P+2)-1)%N;clear - I;lia) (N.le_refl _)).
 rewrite N.sub_diag,Y. reflexivity.
Qed.
End lin3e224_cross.

Module lin3e224_merge.
Import lin3r_rules lin3r_round lin3e190_merge lin3e213_contact lin3e9_inv Znumtheory Zpow_facts lin3e224_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition highState ka l Xs X y r rho m :=
 scene (evenF (qHigh ka)) rho (ls (ls l (btoks Xs)) (btoks [X])) (N.to_nat m) (y-4) r.
End lin3e224_merge.

Module lin3e225_short.
Import lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_five lin3e217_train
 lin3e218_return lin3e27_merge lin3e9_unit lin3e221_loop lin3e223_place lin3e224_cross.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperDebt ka d y :=
 lin3e212_merge.debit (upperP ka) d+4-Z.of_nat y.
Lemma high_eq ka : qHigh ka=PEof (upperP ka).
Proof. unfold qHigh,PEof. lia. Qed.
Lemma far_scales n :
 (depth n+5<=qHigh (level n))%nat.
Proof.
 destruct (older_sizes n) as (H & _). unfold depth,height in *.
 unfold qHigh,level,upperP,Pnx,sizeM,PEof,countT,lin3e209_supply.tsize,lin3e35_kap.PK in *. lia.
Qed.
Definition upperMass ka := lin3e220_merge.mergedMass (upperP ka).
End lin3e225_short.

Module lin3e225_contact.
Import lin3r_rules lin3r_round lin3e213_contact lin3e9_inv lin3e224_cross lin3e225_short.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition highLeft l Xs X := ls (ls l (btoks Xs)) (btoks [X]).
End lin3e225_contact.

Module lin3e225_resume.
Import lin3d25_comp lin3d27_death.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition chargeChild p c := (Z.of_nat c+Uout p+Kd p)%Z.
End lin3e225_resume.

Module lin3e227_upper.
Import lin3d25_window lin3e223_place lin3e34_tr lin3e38_up lin3e38_k2.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition zone ka st := lin3e38_up.zoneOf (upperP ka) (Some st) [].
Definition startL G : lst := ([],G,None,None).
Definition tollL P := lin3d25_window.UoN P+lin3s6_kd.KdC P.
End lin3e227_upper.

Module lin3e261_birth.
Import lin3e41_tow lin3e34_tr lin3e227_upper.
Local Open Scope Z_scope.
Definition seedRoom e u :=
 0<=u /\ Z.max 4100 (MRof (dP e) (dM e)+4)<=u-tollL (dP e).
Definition seedRow e u : lst :=
 ([],(6*lin3e0_fastphi.LpF (dP e))%N,Some (Z.to_N (u-tollL (dP e))),None).
Local Opaque MRof tollL seedRow.
End lin3e261_birth.

Module lin3e297_threshold.
Import lin3e9_unit lin3e214_end lin3e239_charge lin3e227_upper lin3e38_sz lin3e39_sz lin3e42_fast lin3e34_tr lin3e93_sweep.
Local Open Scope Z_scope.
Lemma costs_positive P : RegSz P -> 0<=KR P /\ 0<=tollL P.
Proof.
 intro R. unfold tollL. rewrite UK_R,KR_R by exact R.
 pose proof (L_A _ R). pose proof (n_A _ R). pose proof (A_big _ R). lia.
Qed.
Lemma merge_floor P M : RegA P -> 0<=M -> 200*p4 (P+P)<=MRof P M.
Proof.
 intros [R [C _]] U. unfold MRof. rewrite (psiE0_R P R C),p4plus,p4_eq.
 pose proof (proj1 (charge_limits _ R)).
 assert (0<=128*4^Z.of_nat P*M) by
    (apply Z.mul_nonneg_nonneg;[pose proof (A_big _ R);lia|exact U]).
 lia.
Qed.
End lin3e297_threshold.

Module lin3e228_capacity.
Import lin3e33_lean lin3e35_hcr lin3e223_cycle lin3e38_k2 Znumtheory Zpow_facts lin3e18_geo lin3e27_geo lin3e224_class lin3e224_margin.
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
Definition checkAt ka i t :=
 gates ka i t /\ margin ka i t /\ largeExp ka i t.
End lin3e228_capacity.

Module lin3e227_above.
Import lin3r_rules lin3r_round lin3c3_marker lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition underToken l Xs X y r :=
 lin3w_wipe.CHr (ls (ls l (btoks Xs)) (btoks [X])) [2;y] [Tp] r.
Definition savedRear y r := mk6 *> [S0]^^(y-2) *> mk6 *> r.
End lin3e227_above.

Module lin3e308_gate.
Import lin3e83_law lin3e134_era lin3e134_tok lin3e221_blocks lin3e221_full lin3e115_entry lin3e92_inv lin3e94_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition amount ka i t := Yq ka i (2+t)%nat.
Lemma merge_amount ka i t : (3<=ka)%nat -> valOKh ka i (2+t) ->
 (mergeOK ka i t <-> 160*amount ka i t < 2^pK ka).
Proof.
 intros K V. pose proof (valOKh_exp ka K _ _ V) as E.
 unfold mergeOK, enables, amount.
 rewrite (cross_Y ka K i (2+t) ltac:(lia) E), (lin3e480_prices.bandR_Y ka i (2+t) K ltac:(lia) E).
 pose proof (lin3e92_inv.Yq_pos ka K i (2+t) ltac:(lia) E).
 split; [tauto|intro L; split; [split; [exact V|lia]|exact L]].
Qed.
Lemma amount_next ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) (S t) = 1021 * amount ka i t.
Proof.
 intros K E. unfold amount. replace (2+S t)%nat with (S (2+t)) by lia.
 exact (Yq_next ka K i (2+t) ltac:(lia) E).
Qed.
Lemma amount_two ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) t = 256 * amount ka i t.
Proof. intros K E. apply lin3e105_model.Yq_shift. exact E. Qed.
End lin3e308_gate.
