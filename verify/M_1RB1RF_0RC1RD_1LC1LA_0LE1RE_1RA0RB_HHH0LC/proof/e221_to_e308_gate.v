(* 30 former files, each a module of its old name. *)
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
 intros K V B. unfold smallIndex in B.
 assert (X:expOK i (2+t)) by (unfold expOK,valOKh in *;lia).
 split.
 - split;[exact (valOKh_valOK ka K _ _ V)|].
   apply (cap_exp ka K);[lia|exact X|exact B].
 - split;[exact V|]. unfold bandR. apply Z.leb_le.
   apply (proj1 (bandT_rem ka K i (2+t) ltac:(lia) X)).
   apply (band_exp ka K);[lia|exact X|lia].
Qed.
End lin3e221_next.

Module lin3e222_pair.
Import lin3e35_cst lin3r_rules lin3e35_kap lin3e212_merge lin3e213_pair lin3e115_entry lin3e92_crossz lin3e92_inv lin3e35_size lin3e220_merge lin3m2_ahalf
 lin3e220_choice lin3e222_guard lin3e221_blocks lin3e221_place lin3e221_full.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition produced ka i t :=
 gapAfter ka (i+4) (S t) (countM ka (i+2) (S (2+t))).
Local Opaque Z.of_nat N.of_nat.
Lemma computed_gap ka i t :
 3<=ka -> enables ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof.
 intros K (V & C) (U & D).
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (remT_range ka K (i+4) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) D) as (B & _).
 destruct (can_place ka (i+4) (S t) _ F ltac:(lia)) as (_ & E).
 unfold produced,cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold countM,expense,fixedCost in E. unfold countM.
 replace (2+S t) with (S (2+t)) in E by lia.
 unfold gainM in F,E |- *. lia.
Qed.
Local Transparent Z.of_nat N.of_nat.
Lemma next_test ka i t :
 3<=ka -> mergeOK ka i t -> mergeOK ka (i+2) (S t) ->
 enables ka (i+4) (S t) -> mergeOK ka (i+6) (S (S t)) ->
 childOK ka (i+6) (S (S (2+t))) (produced ka i t).
Proof.
 intros K ((_ & C) & V & _) (M & _) P (_ & _ & B).
 apply lin3e703_bound.extended_test;[exact K|lia|exact V|exact C| |apply computed_gap;assumption].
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
 3*p4 (upperP ka)<=Z.of_N (bigToken s m) /\
 15*(Z.of_N (bigToken s m)-6)=childPsi15 ka i j w+5*childMass3 ka i j w.
Proof.
 intros K B N. split.
 - rewrite (proj1 (sizes_upper ka)),p4plus.
   rewrite <- (proj2 (width_eq ka)),<-p4_eq in B.
   pose proof (token_slack _ _ _ _ _ _ K N) as T. cbv zeta in T.
   set (a:=p4 (sizeM ka)) in *. pose proof (four_pos (sizeM ka)) as A. fold a in A.
   clear - B T A. clearbody a. pose proof (Z.mul_le_mono_nonneg_l _ _ (60*a) ltac:(lia) B). nia.
 - destruct N as (_ & E & M). unfold psi in E. unfold bigToken. clear - E M. lia.
Qed.
Definition lowerGap ka i t X :=
 Z.to_nat (Z.of_N X+2-32*Z.of_N (LpN (PK ka))+12*Z.of_nat (PK ka)+4*remT ka i (2+t)).
Theorem lower_room ka i t X :
 (3<=ka)%nat -> enables ka i t -> 3*p4 (upperP ka)<=Z.of_N X ->
 let w:=lowerGap ka i t X in
 (4098<=X)%N /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t).
Proof.
 intros K (V & C) Y w.
 assert (E:expOK i (2+t)) by (unfold expOK,valOK in *;lia).
 destruct (remT_range ka K i (2+t) ltac:(lia) E C) as (T & _).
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
Proof. intros (_ & H & _). unfold expOK,valOKh in *. lia. Qed.
Lemma normalized_at ka i t : (3<=ka)%nat -> expOK i (2+t) -> Z.of_nat (produced ka i t)=cycleGap ka i (2+t) ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\ childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H W j x w. destruct (three_direct _ _ _ K H) as (B & C & D). unfold cycleGap in W.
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
 (3<=ka)%nat -> gates ka i t ->
 remT ka (i+8) (2+S (S t))=T4 (crK ka) (remT ka i (2+t)).
Proof.
 intros K ((_ & V & _) & _).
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
Lemma upper_class ka i t :
 (3<=ka)%nat -> largeExp ka i t ->
 balanced ka (remT ka i (2+t)) mod mZ (ka+5)=c2K ka.
Proof.
 intros K E. unfold largeExp in E.
 pose proof (factor_balance ka (remT ka i (2+t))) as B.
 rewrite (vv_tok ka K) in B by (unfold expOK;lia).
 pose proof (hres2_K ka K) as R.
 assert (P:0<mZ (ka+5)) by apply mZ_pos.
 apply Z.mod_divide in R;[|lia].
 apply div_mod_eq;[exact P| |unfold c2K;apply Z.mod_mod;lia].
 apply (Gauss _ (lam2-1)).
 2:{ unfold mZ. apply rel_prime_sym. apply rel_prime_Zpower_r;[lia|].
     apply Zgcd_1_rel_prime. reflexivity. }
 rewrite Z.mul_sub_distr_l.
 replace ((lam2-1)*balanced ka (remT ka i (2+t))-(lam2-1)*c2K ka)
   with (vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))-
    (kap2K ka+(lam2-1)*c2K ka)) by (unfold vL;lia).
 rewrite B. apply Z.divide_sub_r;[|exact R].
 apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_mul_r.
 unfold Yq. rewrite p2_pow. apply Z.divide_mul_r. apply mZ_div2. lia.
Qed.
End lin3e224_class.

Module lin3e224_rear.
Import lin3e35_cst lin3e35_kap lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_room lin3e37_lean lin3e92_inv lin3e9_unit lin3e220_merge
 lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e222_values lin3e222_pair
 lin3e16_turn lin3e223_place lin3e223_token lin3e223_return lin3e223_cycle lin3e223_eight lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma rear_at ka i t X : (3<=ka)%nat -> expOK i (2+t) ->
 let W:=lowerGap ka i t X in let g:=cycleRear ka i t W in 2*p4 (upperP ka)<=Z.of_nat W ->
 ((S (sizeM ka)<=upperP ka)%nat -> overOK ka (i+2) (S t) W /\ p4 (upperP ka)<=Z.of_nat (residueM ka (i+2) (2+S t) W)) ->
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K H W g L A. destruct (three_direct _ _ _ K H) as (B & _).
 assert (Q:(S (sizeM ka)<=upperP ka)%nat) by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (A Q) as (O & Y). destruct (gap_child ka (upperP ka) g K Q Y) as (_ & Z0 & _). rewrite Z0.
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
Lemma merge_rear ka i t X : (3<=ka)%nat -> mergeOK ka i t -> mergeOK ka (i+2) (S t) -> 3*p4 (upperP ka)<=Z.of_N X ->
 Z.of_nat (afterChild ka (cycleRear ka i t (lowerGap ka i t X)))=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K E M U. destruct (lower_room _ _ _ _ K (proj1 E) U) as (_ & L & _).
 exact (rear_at ka i t X K (merge_exp _ _ _ E) L (fun Q=>ample_guard _ _ _ _ _ K M Q L)).
Qed.
Definition carryData ka i t s m :=
 childNumbers ka (i+6) (S (S (2+t))) (produced ka i t) s m.
Lemma data_at ka i t s m : (3<=ka)%nat -> expOK i (2+t) -> Z.of_nat (produced ka i t)=cycleGap ka i (2+t) ->
 let w:=produced ka i t in let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in carryData ka i t s m ->
 (3*p4 (upperP ka)<=X /\ 15*(X-6)=childPsi15 ka (i+6) (S (S (2+t))) w+5*childMass3 ka (i+6) (S (S (2+t))) w) ->
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K H W w x X C (L & V). destruct (normalized_at _ _ _ K H W) as (P & M). unfold w in V. rewrite P,M in V. split;[exact L|]. split;[exact V|].
 destruct C as (U & T & _). unfold x. rewrite (bOf_psi _ _ U),<-P,<-T. unfold above,childWidth. lia.
Qed.
Lemma balance_at ka x y s m j d u : (3<=ka)%nat -> 15*(Z.of_N (bigToken s m)-6)=outputPsi ka x+5*outputMass ka x ->
 15*Z.of_N (bOf (above ka) u)=outputPsi ka y-15*psiO0K ka+15*uEcQK ka ->
 Z.of_nat (afterChild ka (cycleRear ka j d (lowerGap ka j d (bigToken s m))))=outputGap ka y (Z.of_N (bigToken s m)) ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=upperBalance ka x y.
Proof. intros K X U R. pose proof (affine_balance ka _ y _ K X) as E. unfold newGap,upperReturn. rewrite R. clear - U E. lia. Qed.
Lemma carry_data ka i t s m :
 (3<=ka)%nat -> gates ka i t -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K H C. pose proof H as (A & B & D & E).
 exact (data_at ka i t s m K (merge_exp _ _ _ A) (computed_gap _ _ _ K (proj1 B) D) C (upper_from_bound _ _ _ _ _ _ K (proj1 (proj2 (next_test _ _ _ K A B D E))) C)).
Qed.
Theorem countdown_balance ka i t j d s m u v :
 (3<=ka)%nat -> gates ka i t -> gates ka j d ->
 carryData ka i t s m -> carryData ka j d u v ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)).
Proof.
 intros K H J A B. destruct (carry_data _ _ _ _ _ K H A) as (L & X & _). destruct (carry_data _ _ _ _ _ K J B) as (_ & _ & U).
 exact (balance_at _ _ _ _ _ _ _ _ K X U (merge_rear _ _ _ _ K (proj1 J) (proj1 (proj2 J)) L)).
Qed.
End lin3e224_rear.

Module lin3e227_relay.
Import lin3r_rules lin3e36_res lin3e92_inv lin3e9_unit lin3e222_child lin3e223_cycle lin3e223_eight lin3e224_class lin3e224_rear.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition balanceAt ka i t := balanced ka (remT ka i (2+t)).
Definition nextEight i := i+8.
Definition twoExtra t := S (S t).
Lemma relay_guard ka i t s m u x :
 3<=ka -> gates ka i t -> gates ka (nextEight i) (twoExtra t) ->
 carryData ka i t s m -> carryData ka (nextEight i) (twoExtra t) u x ->
 let g:=newGap ka (nextEight i) (twoExtra t) s m in
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) u)=balanceAt ka i t)%Z.
Proof.
 intros K H J A B g.
 pose proof (countdown_balance _ _ _ _ _ _ _ _ _ K H J A B) as E.
 unfold nextEight,twoExtra in E. rewrite (cycle_shift ka i t K H) in E. exact E.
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
 intro K. pose proof (CON_K ka K) as C.
 assert (D:4^Z.of_nat (S (2*PK ka+4))=4*4^Z.of_nat (S (2*PK ka+3))).
 { replace (2*PK ka+4)%nat with (S (2*PK ka+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S (PK ka))), fourS, p4_eq in C. lia.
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
 Zpow_facts lin3e38_fin lin3e12_inv2 lin3e17_valb.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition bigSix ka := (6*lin3e0_fastphi.LpF (upperP ka))%N.
Definition qHigh ka := (2*S (upperP ka)+2)%nat.
Definition highPaid ka d rho m :=
 let P:=upperP ka in
 (rho<LpN (qHigh ka))%N /\
 Z.of_N (demand P rho)=lin3e212_merge.debit P d /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*d+OGc (S P) (KR P) true.
Theorem high_cross ka h k c s n G :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 lo2K ka<=d -> 0<=D02K ka+4*d<=4^Z.of_nat (upperP ka) -> d mod lin3e9_inv.mZ h=c ->
 Wok2 (upperP ka) h c=true -> lin3e28_merge.mwin false (upperP ka) k h (Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h))))=true ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d B Band C Wo Win P L.
 pose proof (lv2_window ka h k c K Wo Win) as H. fold (upperP ka) in H. fold P in H.
 destruct H as (S0' & L2 & _ & Lo & Range & Gap & D & _ & Hb & _ & _ & _ & _ & _ & HH).
 assert (V:lo2K ka<=d<=M2K ka).
 { split;[exact B|]. unfold M2K. apply Z.div_le_lower_bound;[lia|].
   clear - Band. unfold D02K,upperP in Band. lia. }
 assert (Cross:lin3e15_cross.CrossG lin3e15_inst.ucfz P d [L]).
 { split;[constructor;[exact HH|constructor]|].
   constructor;[split;[clear - Lo B;lia|exact (Range _ C V)]|constructor]. }
 destruct (lin3e40_cross.mergeU_core lin3e15_inst.ucfz (proj1 lin3e40_lvg.ClsOb_cfz) (proj1 (proj2 lin3e40_lvg.ClsOb_cfz)) (proj2 (proj2 lin3e40_lvg.ClsOb_cfz)) P S0' false k h c (KR P) (D02K ka)
   eq_refl D Win Hb [] s n G T Cross Band C) as (Bs & s1 & n1 & rho & m & X & M & O & Y & Z0).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Z0.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (map Z.to_N)) in Z0. rewrite map_map in Z0.
   replace (map (fun x => Z.to_N (Z.of_N x)) (rev Bs)) with (rev Bs) in Z0.
   2:{ symmetry. rewrite <- (map_id (rev Bs)) at 2. apply map_ext. intro x. apply N2Z.id. }
   cbn [map] in Z0. rewrite N2Z.id in Z0. apply (f_equal (@rev N)) in Z0.
   rewrite rev_involutive in Z0. exact Z0. }
 subst Bs. exists s1,n1,rho,m. split;[exact X|]. split;[exact M|].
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

Module lin3e225_packet.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e17_any lin3e15_psi lin3s7_blk lin3r19_jump lin3e190_merge lin3e213_contact
 lin3e38_lvk lin3e213_train lin3e20_zone lin3e213_pair lin3e203_parent lin3e216_five lin3e218_return lin3e220_boundary lin3e221_loop lin3e223_place
 lin3e224_cross lin3e196_short lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma gap_for_stop n y :
 (p4 (depth n)<=3*Z.of_nat y)%Z -> 12*qHigh (level n)+4<=y.
Proof.
 intro Y. assert (A:qHigh (level n)<=4*depth n).
 { unfold qHigh,upperP,Pnx,depth,height,level,sizeM,PEof. lia. }
 assert (B:10<=depth n) by (unfold depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin (depth n-1) ltac:(lia)) as Z0. rewrite <-p4_eq in Z0.
 replace (depth n) with (S (depth n-1)) in Y by lia. rewrite fourS in Y. lia.
Qed.
Theorem stop_packet q rho m g d B :
 (1<=q)%nat -> 12*q<=g -> (12*Z.of_nat q<=value q d)%Z ->
 (rho<=maxSN (evenF q))%N -> debt q rho g=d ->
 mass (evenF q) rho m g=B ->
 exists X t h, lin3e196_short.stopped q (value q d) B X t h /\
 forall l r, scene (evenF q) rho l m g r -[tm]->* packet KE [] X l t h r.
Proof.
 intros Q G U J D M.
 assert (A:(rho<LpN q)%N) by (change (rho<=LpN q-1)%N in J;pose proof (LpN_pos q);lia).
 set (W:=blkN q rho).
 assert (L:length W=q) by apply blkN_length.
 assert (I:idx W=rho) by (unfold idx,W;rewrite valW_blkN by exact A;lia).
 assert (Pos:(1<=rho)%N).
 { destruct (N.eq_dec rho 0) as [Eq|Ne];[|lia]. clear - Eq J U D Q. rewrite Eq in J,D.
   pose proof (used_psi (evenF q) 0 0 (or_introl eq_refl) J (N.le_refl _)) as Z0.
   rewrite N.sub_diag in Z0. pose proof (base_range q). unfold value in U. unfold debt in D. lia. }
 destruct (identify [] q tE W eq_refl (blk_okG _ _ A) L ltac:(lia)
   (or_introl eq_refl)) as (_ & _ & C & P).
 change (phiFN (evenF q) (idx W)=((2::[])++dg W++[0],tE)) in C.
 change (psi (evenF q) (idx W)=(Ew W+bias [] q tE)%Z) in P.
 rewrite I in C,P.
 pose proof (used_psi (evenF q) rho rho (or_introl eq_refl) J (N.le_refl _)) as R.
 rewrite N.sub_diag in R.
 assert (E:(Ew W-Z.of_nat g=value q d)%Z) by (unfold debt in D;unfold value,base;lia).
 assert (H:data KE [] q (value q d) B W m g).
 { split;[intro Z0;rewrite Z0 in L;cbn in L;lia|]. split;[reflexivity|].
   split;[exact L|]. split;[unfold room;rewrite L;lia|]. split;[exact E|].
   unfold mass,cellsFN in M. rewrite C in M. exact M. }
 destruct (stop_at _ _ _ _ _ _ H ltac:(lia)) as (X & t & h & S1 & Run).
 exists X,t,h. split;[exact S1|]. intros l r. unfold scene. rewrite C. exact (Run l r).
Qed.
End lin3e225_packet.

Module lin3e225_born.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e190_merge lin3e213_contact lin3e13_turn lin3e220_boundary lin3m2_ahalf
 lin3e16_child lin3e196_short lin3e196_born lin3c2_coll lin3c2_phi lin3c9_glue lin3t_lang lin3e225_packet lin3d31_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition collisionData q d B p A t c :=
 exists W h b L, lin3e196_short.stopped q (value q d) B W t h /\
 birth_cost p c /\ c<=4 /\
 lin3s_frame.psweep [3] (enc (dg W ++ [0]))=Some (2::b::L) /\
 A=c7toks (keyE h) b++L /\ Forall (le 2) A.
Definition childAt p A t g l r :=
 cfgR (ls l (A++[0;3+t])) 2 (enc (phiO p (2*Lp p-2))) ([S0]^^g *> r).
Definition obstruction p g r := WOv (S p) *> [S0]^^g *> r.
Theorem birth_free q d B p rho m y :
 1<=q -> 1<=p -> 12*q<=y -> (12*Z.of_nat q<=value q d)%Z ->
 (rho<=maxSN (evenF q))%N -> debt q rho y=d ->
 mass (evenF q) rho m y=B ->
 exists A t c, collisionData q d B p A t c /\
 forall l g r, 4<=g ->
 scene (evenF q) rho l m y (obstruction p g r) -[tm]->+
 childAt p A t (g-c) l r.
Proof.
 intros Q P Y U J D M.
 destruct (stop_packet _ _ _ _ _ _ Q Y U J D M) as (W & t & h & S0' & R).
 pose proof S0' as (_ & _ & N & _ & _ & H).
 destruct (born _ P) as (c & E & F).
 destruct (freeze_ok W N 3 []) as (b & L & Z0).
 exists (c7toks (keyE h) b++L),t,c. split.
 - exists W,h,b,L. split;[exact S0'|]. split;[exact E|].
   split;[exact F|]. split;[exact Z0|]. split;[reflexivity|].
   pose proof (proj1 (psweep_eqv _ _ (le_n _) [3] (2::b::L) ltac:(repeat constructor) Z0)) as T.
   inversion T; subst. match goal with R0:Forall _ (b::L) |- _ => inversion R0;subst end.
   destruct h as [|[|[|h]]]; cbn [keyE c7toks];repeat (apply Forall_cons;[lia|]);assumption.
 - intros l g r G. eapply evstep_progress_trans;[exact (R l _)|].
   unfold birth_cost in E. rewrite (Vpl_head _ P) in E.
   pose proof (lin3c2_coll7 (keyE h) l t _ _ _ _ _ _ _ _ ([S0]^^(g-c) *> r) Z0 E) as C.
   rewrite frozen_ls',keyE_T,keyE_g in C by lia.
   unfold obstruction,childAt. rewrite WOv_D7,(Vpl_head _ P),<-app_assoc.
   replace g with (c+(g-c)) at 1 by lia. rewrite zeros_split. exact C.
Qed.
End lin3e225_born.

Module lin3e225_short.
Import lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_five lin3e217_train
 lin3e218_return lin3e27_merge lin3e9_unit lin3e220_boundary lin3e221_loop lin3e223_place lin3e224_cross.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperDebt ka d y :=
 lin3e212_merge.debit (upperP ka) d+4-Z.of_nat y.
Lemma high_eq ka : qHigh ka=PEof (upperP ka).
Proof. unfold qHigh,PEof. lia. Qed.
Lemma far_scales n :
 (depth n+5<=qHigh (level n))%nat.
Proof.
 destruct (older_sizes n) as (H & _). unfold depth,height in *.
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X). unfold qHigh,level,upperP,Pnx,sizeM,PEof in *. lia.
Qed.
Definition upperMass ka d y :=
 let P:=upperP ka in
 Z.to_nat (d+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat y).
Lemma high_values ka d y rho m :
 highPaid ka d rho m -> (4<=y)%nat ->
 let q:=qHigh ka in let F:=evenF q in
 (rho<=maxSN F)%N /\
 debt q rho (y-4)=upperDebt ka d y /\
 mass F rho (N.to_nat m) (y-4)=upperMass ka d y.
Proof.
 intros (I & D & O) Y q F.
 assert (J:(rho<=maxSN F)%N) by (change (rho<=LpN (qHigh ka)-1)%N;lia).
 split;[exact J|].
 unfold demand in D. rewrite <- high_eq in D.
 split.
 - unfold debt,upperDebt,q,evenF. lia.
 - pose proof (used_psi F rho rho (or_introl eq_refl) J (N.le_refl _)) as E.
   rewrite N.sub_diag in E. unfold lin3e212_merge.debit in D.
   rewrite <- high_eq in D. fold (evenF (qHigh ka)) in D. fold q F in D.
   unfold mass,upperMass. cbv zeta.
   replace ((128*4^Z.of_nat (upperP ka)+1)*d)
     with (128*4^Z.of_nat (upperP ka)*d+d) in O
     by (rewrite Z.mul_add_distr_r,Z.mul_1_l;reflexivity).
   unfold psi in E,D. clear - Y E D O. lia.
Qed.
End lin3e225_short.

Module lin3e225_contact.
Import lin3r_rules lin3r_round lin3e213_contact lin3e9_inv lin3e224_cross lin3e225_short.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition highLeft l Xs X := ls (ls l (btoks Xs)) (btoks [X]).
Definition highContact ka d y l Xs X r :=
 point (qHigh ka) (upperDebt ka d y) (upperMass ka d y) (highLeft l Xs X) r.
End lin3e225_contact.

Module lin3e225_resume.
Import lin3e51_wake lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_train lin3d25_comp lin3d27_death lin3d31_death lin3w_episodes lin3d0_closure.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition afterReturn p l t W g r :=
 cfgR l (3+t) (enc (2::dg W))
  ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> [S0]^^g *> r)).
Definition chargeChild p c := (Z.of_nat c+Uout p+Kd p)%Z.
Lemma restore W : lin3d23_casc.wfold (lin3k_phi.stk (1::dg W)) [Tp]=enc (2::dg W).
Proof.
 unfold lin3d23_casc.wfold. change (fw (lin3k_phi.stk (1::dg W)) [Tp]=enc (2::dg W)).
 erewrite fw_walk by (apply walk_stk;[discriminate|reflexivity]).
 cbn [tl0 inc_head]. rewrite app_nil_r. reflexivity.
Qed.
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

Module lin3e354_birth.
Import lin3t_round lin3k_phi lin3b1_jump lin3e196_born lin3e9_unit lin3e35_kap lin3e35_cst lin3s3_fdesc lin3c2_phi.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma birth_round p c : 1<=p -> birth_cost p c -> c=cQ (S p).
Proof.
 intros P C.
 pose proof (lin3c1_entry.Lp_ge5 p P) as L. unfold cQ. replace (S p-1) with p by lia.
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq.
 replace (2*N.of_nat (Lp p)-1)%N with (N.of_nat (2*Lp p-1)) by lia.
 rewrite phiOF_eq. unfold phiO.
 replace (2*Lp p-1=?0) with false by (symmetry;apply Nat.eqb_neq;lia).
 replace (2*Lp p-1<=?Lp p) with false by (symmetry;apply Nat.leb_gt;lia).
 replace (2*Lp p-1-Lp p-1) with (Lp p-2) by lia.
 pose proof (lin3k_phi.bridge [0] (blk p (Lp p-2)) t1 ltac:(repeat constructor) (or_intror eq_refl)) as J.
 cbn [app] in J. rewrite J.
 unfold birth_cost,Vpl,WP in C. rewrite (WP_split p P) in C. cbn [dg pdig app] in C.
 change (1::0::dg (blk p (Lp p-2))++[0]) with ([1;0]++dg (blk p (Lp p-2))++[0]) in C.
 rewrite (dsweep_dig [1;0] _ tE ltac:(discriminate) ltac:(repeat constructor) (or_introl eq_refl)) in C.
 destruct (rnd (blk p (Lp p-2))) as [[v d] e]. inversion C. reflexivity.
Qed.
End lin3e354_birth.

Module lin3e496_fund.
Import lin3e35_cst lin3e213_train lin3e35_kap lin3e20_zone lin3e216_room lin3e83_law lin3e223_place lin3e223_token lin3e493_land lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem lower_from_range ka i t X :
 (4<=ka)%nat -> (2*(2+t)+5<=i<=12*ka)%nat -> 3*p4 (upperP ka)<=Z.of_N X ->
 let w:=lowerGap ka i t X in
 (4098<=X)%N /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t).
Proof.
 intros H I Y w. assert (K:(3<=ka)%nat) by lia.
 destruct (early_data ka i (2+t) H ltac:(lia) ltac:(clear - I;lia)) as (D & [T _] & _).
 rewrite (KR_K ka K) in D.
 pose proof (compare_p4 (S (S (S (PK ka)))) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 rewrite !fourS in U. pose proof (lin3e17_law.LpN_Z (PK ka)) as L.
 rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as G.
 change (4096<=p4 (upperP ka)) in G.
 unfold w,lowerGap. lia.
Qed.
End lin3e496_fund.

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
 unfold mergeOK, enables, bandR, amount.
 rewrite Z.leb_le, (cross_Y ka K i (2+t) ltac:(lia) E).
 pose proof (bandT_rem ka K i (2+t) ltac:(lia) E) as B.
 rewrite (bandT_Y ka K i (2+t) ltac:(lia) E) in B.
 pose proof (valOKh_valOK ka K _ _ V).
 pose proof (lin3e92_inv.Yq_pos ka K i (2+t) ltac:(lia) E).
 split.
 - intros (_ & _ & M). apply B. exact M.
 - intro L. split;[split;[assumption|lia]|split;[exact V|apply B; exact L]].
Qed.
Lemma amount_next ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) (S t) = 1021 * amount ka i t.
Proof.
 intros K E. unfold amount. replace (2+S t)%nat with (S (2+t)) by lia.
 exact (Yq_next ka K i (2+t) ltac:(lia) E).
Qed.
Lemma amount_two ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) t = 256 * amount ka i t.
Proof. intros K E. apply lin3e94_reg.Yq_i2; auto; lia. Qed.
End lin3e308_gate.
