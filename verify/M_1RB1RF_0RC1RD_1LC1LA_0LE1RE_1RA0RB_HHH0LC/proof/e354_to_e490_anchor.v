(* 43 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e115_to_e362_gate e116_to_e208_marker e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn
 e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e196_balance_to_balance e196_to_e205_collision e197_bounds_to_dash e197_to_e213_contact
 e19_to_e21_chk e208_to_e371_end e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e224_to_e483_uniform e225_return_to_start
 e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e354_to_e484_width e362_to_e363_upper e36_to_e78_old e39_to_e365_tight
 e480_to_e487_window e485_to_e486_res e51_to_e111_item e54_to_e121_law e74_to_e196_spill e76_to_e121_irr e77_to_perf_ta e83_to_e89_tokj e84_to_zq_form
 e89_arr_to_arr e89_to_e701_range e92_to_e509_factor e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3e484_form.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e354_birth.
Import List lin3t_round lin3k_phi lin3b1_jump lin3e196_born lin3e225_resume lin3e108_end lin3e9_unit lin3e35_kap lin3e35_cst lin3s3_fdesc
 lin3e106_cons lin3e98_frz0 lin3c2_phi.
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
Theorem child_fee_exact p c : 1<=p -> birth_cost p c -> chargeChild p c=Z.of_nat (Nfz p).
Proof.
 intros P H. unfold chargeChild. rewrite (birth_round _ _ P H).
 pose proof (UKg_gen p P) as K. rewrite kap_kapG,LpN_eq in K. unfold UKg in K.
 pose proof (cQ_gen p P). pose proof (Nfz_kap p P). lia.
Qed.
End lin3e354_birth.

Module lin3e360_head.
Import lin3e35_kap lin3e36_res lin3e38_lvk lin3e205_arrival lin3e208_gaps lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e197_turn
 lin3e213_train lin3e360_gap lin3e360_pair lin3e89_climb lin3e360_lower lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma offset_upper ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (c<=4)%nat ->
 offsetE ka i c<=4000*p4 (P0K ka).
Proof.
 intros H J C.
 assert (A:Z.of_nat (Z.to_nat (startCost ka))=startCost ka).
 { unfold startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat (Z.to_nat (startCost ka))<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train ka i _ c H J C U) as G.
 unfold offsetE. rewrite fourS in G. lia.
Qed.
Lemma leading_diff ka i a :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (i+2=i0K ka+a)%nat ->
 480000*p4 (P0K ka) - 90*pZ ka - 210 <=
 15*(arriveV ka i+p4 (S (baseE ka)))-bA15 ka a.
Proof.
 intros H J I. pose proof (cost_lead ka i a H J I) as L.
 pose proof (value_identity ka i) as V. cbv zeta in V.
 assert (A:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact H. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 pose proof (four_pos (P0K ka)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (P0K ka)) ltac:(lia) L) as T.
 unfold bA15. rewrite A,V. ring_simplify in T. ring_simplify. lia.
Qed.
Definition creditA ka i a c := sentE ka i c-2-roomK ka a-bA15 ka a/15.
Theorem first_paid ka nn i a c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (i+2=i0K ka+a)%nat ->
 fitsK ka nn -> (a+2<=nn)%nat -> (c<=4)%nat ->
 25000*p4 (P0K ka)<=creditA ka i a c.
Proof.
 intros H J I F A C.
 pose proof (leading_diff _ _ _ H J I) as B.
 pose proof (offset_upper _ _ _ H J C).
 pose proof (low_room ka nn a H F A) as R. rewrite fourS in R.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold creditA,sentE. unfold baseE,pZ in *. lia.
Qed.
End lin3e360_head.

Module lin3e360_limit.
Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap lin3e196_short lin3e196_born lin3e17_val lin3e38_lvk
 lin3e205_four lin3e205_arrival lin3e212_bill lin3e197_turn lin3e91_irr lin3e216_room lin3e213_train lin3e356_width lin3e360_gap lin3e360_pair
 lin3e354_birth lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma entry_upper ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 arriveV ka i <= 2*p4 (baseE ka).
Proof.
 intros H J.
 destruct (start4 ka i H J) as (_ & _ & (V & _) & _).
 set (p:=P0K ka) in *.
 assert (A:p4 (baseE ka)=64*p4 p*p4 p).
 { replace (baseE ka) with (3+(p+p))%nat by (unfold baseE,p;lia).
   rewrite !p4plus. change (p4 3) with 64. ring. }
 rewrite A. unfold arriveV,delta. fold p. rewrite absI_aff,dtsN_length.
 pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite <-!p4_eq in D |- *. rewrite fourS.
 pose proof (four_pos p). pose proof (Z.mul_nonneg_nonneg (p4 p) (atV ka i) ltac:(lia) ltac:(lia)).
 ring_simplify in D. ring_simplify. nia.
Qed.
Lemma small_token ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 4*sentE ka i c<=25*p4 (baseE ka).
Proof.
 intros H J B. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 pose proof (entry_upper ka i H J).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (compare_p4 (S (S (S (S (S (S (P0K ka))))))) (baseE ka) ltac:(unfold baseE;lia)) as K.
 rewrite !base_scale in K.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 unfold sentE,offsetE. fold u. rewrite fourS. unfold baseE in *. lia.
Qed.
End lin3e360_limit.

Module lin3e360_price.
Import lin3e35_kap lin3e36_res lin3e196_born lin3e17_law lin3e38_lvk lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e213_train lin3e360_gap
 lin3e360_pair lin3e89_climb lin3e115_entry lin3e360_limit lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma place_floor ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 13*p4 (baseE ka)<=2*C0K ka a.
Proof.
 intros H F A.
 destruct (pair_facts _ _ _ H F A) as (_ & _ & _ & _ & _ & M & _).
 assert (K:30*KzK ka a+13<=7*fZ ka) by (unfold fZ;lia).
 assert (S1:fZ ka * fZ ka=4*p4 (baseE ka)).
 { rewrite fZ_pow by exact H. rewrite <-Z.pow_add_r by lia. rewrite <-fourS,p4_eq.
   unfold baseE. f_equal. lia. }
 assert (P:0<=fZ ka) by (rewrite fZ_pow by exact H;apply Z.pow_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) P K) as B.
 assert (C:60*p4 (baseE ka)<=bA15 ka a).
 { unfold bA15,pZ. rewrite Z.mul_add_distr_l in B. rewrite Z.mul_assoc in B.
   rewrite (Z.mul_comm (fZ ka) 30),<-Z.mul_assoc in B.
   rewrite (Z.mul_assoc (fZ ka) 7), (Z.mul_comm (fZ ka) 7),<-Z.mul_assoc in B. lia. }
 pose proof (lin3e17_law.LpN_Z (PK ka)) as T. rewrite <-p4_eq in T.
 replace (S (PK ka)) with (baseE ka) in T by (unfold baseE,PK;lia).
 pose proof (lin3e38_lvk.p4_lin (baseE ka) ltac:(unfold baseE;unfold P0K;lia)) as L. rewrite <-p4_eq in L.
 unfold C0K.
 assert (Q:Z.of_nat (PK ka)+1=Z.of_nat (baseE ka)) by (unfold PK,baseE;lia). lia.
Qed.
Lemma no_full_place ka nn i a c y :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 birth_cost (P0K ka) c -> Z.of_nat y=sentE ka i c ->
 4*Z.of_nat (gapNext ka a y)+p4 (baseE ka)<=4*C0K ka a.
Proof.
 intros H J F A B Y. pose proof (small_token ka i c H J B).
 pose proof (place_floor _ _ _ H F A).
 pose proof (four_pos (baseE ka)).
 unfold gapNext,roomK,gZ,pZ. lia.
Qed.
End lin3e360_price.

Module lin3e360_drop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e35_cst lin3e196_born lin3c3_marker lin3e36_resK lin3e89_pop
 lin3e210_pair lin3e12_place lin3e213_train lin3e360_gap lin3e360_pair lin3e89_climb lin3e115_entry lin3e360_price lin3e9_unit lin3e360_head
 lin3e83_law lin3e108_end lin3s3_fdesc lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition freshAt ka a l g R :=
 cfgR (ls l [2;Z.to_nat (tok1 ka (i0K ka+a))]) 2
  (lin3k_phi.enc (phiO (PK ka) (2*Lp (PK ka)-2)))
  (tc t1 *> [S0]^^g *> mk6 *> R).
Theorem one_paid ka nn i a c y :
 3<=ka -> S i<=i0K ka -> i+2=i0K ka+a ->
 fitsK ka nn -> a+2<=nn -> birth_cost (P0K ka) c -> c<=4 ->
 Z.of_nat y=sentE ka i c ->
 (Z.of_nat (gapNext ka a y)=sentE ka i c-2-roomK ka a)%Z ->
 exists g, Z.of_nat g=creditA ka i a c /\
 (25000*p4 (P0K ka)<=Z.of_nat g /\
   p4 (baseE ka)<=4*(UKg (PK ka)-Z.of_nat g))%Z /\
 placeB (PK ka) (Z.to_N (sA ka a)) (N.of_nat (gapNext ka a y))=None /\
 forall l R, atNext ka a y l R -[tm]->* freshAt ka a l g R.
Proof.
 intros H J I F A B C Y Gap.
 pose proof (first_paid _ _ _ _ _ H J I F A C) as L.
 pose proof (no_full_place _ _ _ _ _ _ H J F A B Y) as U.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & P & T).
 pose proof (four_pos (P0K ka)). pose proof (four_pos (baseE ka)).
 set (G:=N.of_nat (gapNext ka a y)).
 set (cost:=bOf (S (PK ka)) s) in *.
 assert (D:(cost<=G)%N) by (unfold G;unfold creditA in L;lia).
 set (g:=N.to_nat (G-cost)).
 assert (E:Z.of_nat g=creditA ka i a c) by (unfold g,G,creditA;unfold G in D;lia).
 assert (K:(p4 (baseE ka)<=4*(UKg (PK ka)-Z.of_nat g))%Z).
 { rewrite UKg_C, (UoP_K _ H),(KdP_K _ H). unfold C0K in U. unfold creditA in E. lia. }
 exists g. split;[exact E|]. split;[split;[lia|exact K]|].
 split.
 - unfold placeB. rewrite Es,N2Z.id. fold G cost.
   rewrite (proj2 (N.leb_le _ _) W),(proj2 (N.leb_le _ _) D). cbn [andb].
   rewrite UKg_C in K. unfold g in K.
   destruct (0 <=? Z.of_N (G-cost)-lin3d25_window.UoN (PK ka)-lin3s6_kd.KdC (PK ka))%Z eqn:Eq;[apply Z.leb_le in Eq;lia|reflexivity].
 - intros l R. unfold atNext,freshAt.
   rewrite Es,En,<-T.
   replace (2*P0K ka+3) with (S (PK ka)) by (unfold PK;lia).
   replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) by lia.
   replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) by lia.
   replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
   pose proof (flevel_bOf (S (PK ka)) s G ltac:(unfold PK;lia) D) as Step.
   pose proof (proj2 (flevel_spec (S (PK ka)) t1 s G cost l (N.to_nat n) (mk6 *> R) (or_intror eq_refl)
     ltac:(unfold PK;lia) W Step)) as Run.
   replace (S (PK ka)-1) with (PK ka) in Run by lia.
   unfold G in Run. rewrite Nat2N.id in Run. exact Run.
Qed.
End lin3e360_drop.

Module lin3e360_range.
Import lin3t_round lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap lin3e196_born lin3e38_lvk lin3e208_value
 lin3e212_bill lin3e197_turn lin3e216_room lin3e213_train lin3e356_width lin3e360_gap lin3e360_pair lin3e354_birth lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma early_bounds ka i c :
 3<=ka -> S i<=i0K ka -> birth_cost (P0K ka) c ->
 let e:=baseE ka in
 (p4 (S e)<=sentE ka i c<=9*p4 e)%Z.
Proof.
 intros H J B e.
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 set (u:=Z.to_nat (startCost ka)).
 assert (A:(Z.of_nat u=startCost ka)%Z).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 pose proof (Ew_ub X) as T. rewrite L,E,<-p4_eq in T.
 pose proof (high_value ka i H J).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (compare_p4 (S (S (S (S (S (P0K ka)))))) e ltac:(unfold e,baseE;lia)) as K.
 rewrite !base_scale in K.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 unfold sentE,offsetE. fold u e. unfold e,baseE in *. rewrite fourS in T |- *. lia.
Qed.
End lin3e360_range.

Module lin3e361_price.
Import lin3e21_res lin3e35_kap lin3e36_res lin3e36_resK lin3e89_arr lin3e213_train lin3e89_climb lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma step_k ka a : (3<=ka)%nat -> 4*KzK ka a<=KzK ka (S a).
Proof.
 intro H. pose proof (gk_GK ka H (i0K ka+a) 1) as A. cbn [gk] in A.
 replace (i0K ka+a+1)%nat with (i0K ka+S a)%nat in A by lia.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A. unfold KzK,dZK,pZ,gZ. lia.
Qed.
Lemma head_price ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+4<=nn)%nat ->
 23*p4 (2*P0K ka+3)<=4*(bA15 ka a/15).
Proof.
 intros H F A.
 destruct (pair_facts ka nn (S (S a)) H F ltac:(lia)) as (_ & _ & _ & _ & _ & M & _).
 pose proof (step_k ka a H). pose proof (step_k ka (S a) H).
 assert (K:16*(30*KzK ka a)<=7*fZ ka) by (unfold fZ;pose proof (Z.square_nonneg (wZ ka));unfold Z.square in *;lia).
 assert (S1:fZ ka * fZ ka=4*p4 (2*P0K ka+3)).
 { rewrite fZ_pow by exact H. rewrite <-Z.pow_add_r by lia. rewrite <-fourS,p4_eq.
   f_equal. lia. }
 assert (P:0<=fZ ka) by (rewrite fZ_pow by exact H;apply Z.pow_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) P K) as B.
 rewrite Z.mul_assoc,(Z.mul_comm (fZ ka) 16),<-Z.mul_assoc in B.
 rewrite (Z.mul_assoc (fZ ka) 30), (Z.mul_comm (fZ ka) 30),<-Z.mul_assoc in B.
 rewrite (Z.mul_assoc (fZ ka) 7),(Z.mul_comm (fZ ka) 7),<-Z.mul_assoc in B.
 unfold bA15,pZ. lia.
Qed.
End lin3e361_price.

Module lin3e361_credit.
Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e35_cst lin3e82_word lin3e136_gap lin3e196_short lin3e196_born lin3e38_lvk lin3e205_four
 lin3e205_arrival lin3e36_resK lin3e89_arr lin3e89_pop lin3e212_bill lin3e197_turn lin3e216_room lin3e213_train lin3e356_width lin3e214_end
 lin3e360_gap lin3e360_pair lin3e360_lower lin3e360_head lin3e354_birth lin3e361_price lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lead_cap ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*(arriveV ka i+p4 (S (baseE ka)))<=88*p4 (baseE ka).
Proof.
 intros H J. pose proof (value_identity ka i) as V. cbv zeta in V.
 destruct (start4 ka i H J) as (_ & _ & (A & _) & _).
 assert (K:p4 (baseE ka)=64*p4 (P0K ka)*p4 (P0K ka)).
 { replace (baseE ka) with (3+(P0K ka+P0K ka))%nat by (unfold baseE;lia).
   rewrite !p4plus. change (p4 3) with 64. ring. }
 pose proof (four_pos (P0K ka)).
 pose proof (Z.mul_nonneg_nonneg (p4 (P0K ka)) (atV ka i) ltac:(lia) ltac:(lia)).
 rewrite V,K. ring_simplify. lia.
Qed.
Lemma token_cap ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 sentE ka i c<=6*p4 (baseE ka).
Proof.
 intros H J B. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 pose proof (lead_cap ka i H J).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (compare_p4 (S (S (S (S (S (S (P0K ka))))))) (baseE ka) ltac:(unfold baseE;lia)) as K.
 rewrite !base_scale in K.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 unfold sentE,offsetE. fold u. unfold baseE in *. lia.
Qed.
Theorem credit_bound ka nn i a c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 fitsK ka nn -> (a+4<=nn)%nat ->
 4*creditA ka i a c<=p4 (S (PK ka)).
Proof.
 intros H J B F A. pose proof (head_price _ _ _ H F A).
 pose proof (token_cap ka i c H J B).
 replace (S (PK ka)) with (baseE ka) by (unfold PK,baseE;lia).
 unfold creditA,baseE,roomK,gZ,pZ in *. lia.
Qed.
End lin3e361_credit.

Module lin3e361_rear.
Import lin3e35_kap lin3e36_res lin3e136_gap lin3e196_born lin3e36_resK lin3e197_turn lin3e209_supply lin3e216_room lin3e213_train lin3e226_descent
 lin3e361_train lin3e361_end lin3e361_merge lin3e360_head lin3e360_gap lin3e360_pair lin3e361_credit lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma long_rear ka i c v b :
 3<=ka -> S i<=i0K ka ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 Z.of_nat b=leftE ka i c v -> long_space (PK ka) b.
Proof.
 intros H J V B.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (compare_p4 (S (S (S (sizeE (PK ka))))) (S (next_size (P0K ka)))
   ltac:(unfold sizeE,tailSize,PK,next_size,end_size,tsize;lia)) as M.
 rewrite (base_scale (S (sizeE (PK ka)))),base_scale,fourS in M.
 pose proof (compare_p4 (baseE ka) (sizeE (PK ka)) ltac:(unfold baseE,sizeE,tailSize,PK;lia)).
 pose proof (compare_p4 (S (S (PbK ka))) (baseE ka) ltac:(unfold PbK,baseE;lia)).
 pose proof (p4_Lp (baseE ka-1)) as L. replace (S (baseE ka-1)) with (baseE ka) in L
  by (unfold baseE;lia).
 pose proof (lin3e360_limit.entry_upper ka i H J).
 pose proof (four_pos (baseE ka)).
 unfold leftE,offsetE,startCost,exitCost in B. rewrite (fourS (baseE ka)) in B.
 unfold long_space. lia.
Qed.
Lemma both_spaces ka nn i a c b v g :
 3<=ka -> S i<=i0K ka -> fitsK ka nn -> a+4<=nn ->
 birth_cost (P0K ka) c -> Z.of_nat g=creditA ka i a c ->
 (25000*p4 (P0K ka)<=Z.of_nat g)%Z ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 Z.of_nat b=leftE ka i c v ->
 short_space (PK ka) g /\ long_space (PK ka) b.
Proof.
 intros H J F A B G L V E. split;[|exact (long_rear _ _ _ _ _ H J V E)].
 pose proof (PZ ka H). pose proof (lZ ka H). pose proof (four_pos (P0K ka)).
 split;[unfold PK;lia|]. split;[lia|]. rewrite G. exact (credit_bound _ _ _ _ _ H J B F A).
Qed.
End lin3e361_rear.

Module lin3e365_budget.
Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e136_gap lin3e38_lvk lin3e208_gaps lin3e212_bill lin3e197_turn lin3e197_dash
 lin3e209_supply lin3e216_room lin3e213_train lin3e356_width lin3e214_end lin3e359_end lin3e360_gap lin3e35_cst lin3e359_train lin3e359_cross
 lin3e359_turn lin3e359_walk lin3e225_return lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma early_width ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 Z.of_nat (pair_width ka i)<=5000*p4 (S (P0K ka)).
Proof.
 intros H J. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (c & X & n & _ & C & L & _ & N & Run).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 pose proof (before_train ka i u c H J C U).
 rewrite cl_P in W by (discriminate||reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T. lia.
Qed.
Lemma returned_bound p J : (10<=p)%nat -> windowV p J -> returnV p J<=p4 (S (next_size p)).
Proof.
 intros H A. destruct (regular_train p J H A) as (_ & B & F).
 exact (proj2 (proj2 (regular_end _ _ H B F))).
Qed.
Lemma initial_budget p u w z :
 (10<=p)%nat -> Z.of_nat u<=60*p4 (S p) ->
 Z.of_nat w<=5000*p4 (S p) -> Z.of_nat z<=3*p4 (S (wide p)) ->
 Z.of_nat (u+w+first_cost p z+fee p)<=p4 (S (next_size p)).
Proof.
 intros H U W Z.
 pose proof (train_limit (S (S p)) (wide p) ltac:(unfold wide;lia) ltac:(unfold wide;lia)) as F.
 pose proof (train_limit (2*p) (wide p) ltac:(unfold wide;lia) ltac:(unfold wide;lia)) as T.
 pose proof (p4_Lp (wide p-1)) as L.
 replace (S (wide p-1)) with (wide p) in L by (unfold wide;lia).
 pose proof (compare_p4 (S p) (wide p) ltac:(unfold wide;lia)).
 pose proof (compare_p4 (7+wide p) (S (next_size p)) ltac:(unfold next_size,end_size,tsize,wide;lia)) as A.
 rewrite p4plus in A. change (p4 7) with 16384 in A. rewrite fourS in Z.
 unfold trainMass in *. unfold first_cost,fee. pose proof (four_pos (wide p)). lia.
Qed.
End lin3e365_budget.

Module lin3e365_start.
Import lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e36_res lin3e203_ret lin3e356_width lin3e360_open lin3e359_return lin3e359_end lin3e359_size
 lin3e359_stack lin3e365_budget lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition start4_at m Fb R v h :=
 let p:=P0K (S m+2) in
 lin3w_wipe.CHr (from_index m Fb 4) [2;v] [Tp] (trainE (next_size p) h R).
Theorem stack_budget m Fb R d src :
 5<=i0K (S m+2) -> regular_stack m Fb R d src ->
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 exists v h, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ d-power q<=Z.of_nat h)%Z /\
 src -[tm]->+ start4_at m Fb R v h.
Proof.
 intros J (c & x & y & u & b & v & h & C & D & Y & _ & U & _ & A & E & (V & G) & Run) ka p q.
 assert (K:3<=ka) by (unfold ka;lia).
 assert (P:10<=p) by (unfold p;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 fold ka p q in C,D,Y,U,A,E,V,G,Run. fold ka in J.
 pose proof (proj2 (regular_supply ka 0 c x y K ltac:(lia) C D Y)) as L.
 pose proof (initial_budget p u (pair_width ka 2) _ P (proj2 U) (early_width ka 2 K ltac:(lia)) L) as T.
 pose proof (returned_bound p _ P A) as F. fold q in F,T.
 exists v,h. split;[split;[clear - E V T F;lia|exact G]|exact Run].
Qed.
End lin3e365_start.

Module lin3e365_anchor.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e137_cnt lin3e196_born lin3e36_resK lin3e361_train lin3e361_end lin3e361_merge lin3e361_zero
 lin3e213_contact lin3e361_join lin3e360_open lin3e359_end lin3e360_pair lin3e360_head lin3e360_gap lin3e365_start lin3e360_next lin3e360_range
 lin3e360_drop lin3e361_rear lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition anchored ka a v c b g :=
 let q:=PK ka in
 birth_cost (P0K ka) c /\ c<=4 /\
 Z.of_nat b=leftE ka 4 c v /\ Z.of_nat g=creditA ka 4 a c /\
 short_space q g /\ long_space q b /\
 Z.of_nat (zerosE q g b)=(Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g)%Z /\
 (12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z.
Theorem anchor_eight m Fb R nn a v h :
 let ka:=S m+2 in
 5<=i0K ka -> fitsK ka nn -> a+4<=nn -> i0K ka+a=6 ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b g, anchored ka a v c b g /\
 start4_at m Fb R v h -[tm]->+ stack8 m Fb R a g b h.
Proof.
 intros ka J F A I V. assert (H:3<=ka) by (unfold ka;lia).
 destruct (early_descent ka 4 v H J (Z.le_trans _ _ _ (funds_next ka H) V))
   as (c & y & b & B & C & (Y & _) & (E & _) & T).
 pose proof (proj1 (early_bounds ka 4 c H J B)) as L. rewrite <-Y in L.
 destruct (next_base ka nn a y H F ltac:(lia) L) as ((U & _) & Next).
 rewrite Y in U. rewrite I in Next.
 destruct (one_paid ka nn 4 a c y H J (eq_sym I) F ltac:(lia) B C Y U)
   as (g & G & (Lo & _) & _ & Fresh).
 destruct (both_spaces ka nn 4 a c b v g H J F A B G Lo V E) as (P & Q).
 destruct (short_zero _ _ _ P Q) as (Bound & Step).
 exists c,b,g. split.
 - exact (conj B (conj C (conj E (conj G (conj P (conj Q Bound)))))).
 - unfold start4_at. fold ka. rewrite take_pair by
     (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   eapply progress_trans;[exact (T _ _)|].
   rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   eapply progress_trans;[exact (Next _ _)|].
   eapply evstep_progress_trans;[exact (Fresh _ _)|].
   unfold freshAt,stack8. fold ka.
   replace (baseE ka) with (S (PK ka)) by (unfold baseE,PK;lia). exact (Step _ _ _).
Qed.
End lin3e365_anchor.

Module lin3e365_merge.
Import lin3r_rules lin3e35_kap lin3e36_res lin3m2_ahalf lin3c3_marker lin3e36_resK lin3e216_room lin3e20_zone lin3e115_entry lin3e362_place
 lin3e361_train lin3e361_end lin3e361_zero lin3e361_join lin3e360_open lin3e359_return lin3e359_end lin3e362_room lin3e362_gate lin3e365_anchor
 lin3e220_front lin3e220_merge lin3e213_pair lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition suffix12 m R h := mk6 *> trainE (next_size (P0K (S m+2))) h R.
End lin3e365_merge.

Module lin3e483_price.
Import lin3t_round lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance lin3b1_jump lin3e35_cst lin3e82_word lin3e36_ar lin3e196_short lin3e196_born
 lin3e38_lvk lin3e212_bill lin3e197_turn lin3e213_train lin3e356_width lin3e354_birth lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma sent_band ka i c : 3<=ka -> S i<=i0K ka -> birth_cost (P0K ka) c ->
 let z:=p4 (P0K ka) in
 (0<=sentE ka i c-arriveV ka i-p4 (S (baseE ka))<=300*z)%Z.
Proof.
 intros H J B z. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (b & X & n & F & _ & L & E & N & Run).
 replace c with b by (rewrite (birth_round (P0K ka) _ ltac:(lia) B),(birth_round (P0K ka) _ ltac:(lia) F);reflexivity).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 rewrite cl_P in W by (discriminate || reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as R. rewrite <-p4_eq in R.
 rewrite fourS in N. unfold sentE,offsetE,z,baseE. fold u. lia.
Qed.
Local Open Scope Z_scope.
Lemma small_strength l W E A s :
  21 <= l -> 1 <= E -> 5*A+1=E ->
  65536*((3*l+1)*E) <= W -> s=40*l+84+cz l*A ->
  16*(4*cz l*W*E - 4*W + 2*s - 8)<=W*W.
Proof.
  intros Hl He Ha HW Hs. unfold cz in *.
  assert (T : 3*l+1 <= (3*l+1)*E) by nia.
  assert (U : (348+120*(3*l+1))*E <= 126*((3*l+1)*E)) by nia.
  assert (B : 0 <= s <= W) by nia.
  replace (4*(348+120*(3*l+1))*W*E) with (4*((348+120*(3*l+1))*E)*W) by ring.
  assert (C:64*((348+120*(3*l+1))*E)*W<=W*W) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma small_every_index ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 4*strength ka i<=p4 (P0K ka).
Proof.
 intros H I.
 assert (W:65536*((3*Z.of_N (lK ka)+1)*Z.of_N (16^N.of_nat i))<=Z.of_N (WK ka)).
 { pose proof (Pb_val ka H) as B. pose proof (lin3e36_res.lK_lin ka H) as L.
   pose proof (lK_ge ka H) as G. unfold i0K in I.
   pose proof (Nat.Div0.mul_div_le ka 2).
   pose proof (W_sz ka H (S (S i)) ltac:(lia)) as E.
   rewrite !Nat2N.inj_succ, !N.pow_succ_r' in E.
   rewrite <- (uZ ka H). lia. }
 pose proof (small_strength _ _ _ _ _ (lZ ka H) (o_E1 ka i H I)
    (o_AE ka i H I) W (o_sZ ka i H)) as T.
 pose proof (WWZ ka H) as M. rewrite <-p4_eq,fourS in M. unfold strength. lia.
Qed.
Local Open Scope nat_scope.
Lemma strength_jump ka i : 3<=ka -> i+3<=i0K ka ->
 let z:=p4 (P0K ka) in
 (200<=atV ka (i+2)-atV ka i /\
  4*(atV ka (i+2)-atV ka i)<=z)%Z.
Proof.
 intros K J z. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (fresh_bounds ka (S i) K ltac:(lia)).
 pose proof (growth ka (S i) K ltac:(lia)).
 pose proof (growth ka (S (S i)) K ltac:(lia)).
 pose proof (gap_range ka i K ltac:(lia)).
 pose proof (gap_range ka (i+2) K ltac:(lia)).
 unfold atV. replace (i+2) with (S (S i)) in * by lia.
 unfold PbK in *. split;[lia|]. pose proof (small_every_index ka (S (S (S i))) K ltac:(lia)) as V. unfold z. lia.
Qed.
End lin3e483_price.

Module lin3e364_cost.
Import lin3e35_kap lin3e36_res lin3e196_balance lin3e17_any lin3b1_jump lin3r20_round lin3e136_gap lin3e196_spill lin3e196_born lin3s7_blk lin3e136_d1
 lin3e89_arr lin3e9_inv lin3e354_birth lin3e106_kc lin3e108_end lin3e35_cst lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma initial_charge ka c : (3<=ka)%nat -> birth_cost (P0K ka) c -> c=4%nat.
Proof.
 intros H B. pose proof (PZ ka H). pose proof (lZ ka H).
 rewrite (birth_round (P0K ka) c ltac:(lia) B).
 pose proof (cQ_gen (P0K ka) ltac:(lia)) as K.
 rewrite (kap3_P0K ka H),(kap2_P0 ka H) in K. lia.
Qed.
Lemma initial_cost ka i : (3<=ka)%nat ->
 costE (PbK ka) (strength ka i)=strength ka i+3*pZ ka+7.
Proof.
 intro H. unfold costE,PbK,pZ. rewrite (cOv_K ka H).
 unfold lin3r20_round.gB. rewrite lin3r20_round.blkS_0.
 cbn [cellsW ccl]. pose proof (kap1_P0K ka H) as K. unfold kapG in K. rewrite K. lia.
Qed.
Lemma old_word q : (1<=q)%nat ->
 Ew (W0 q)=p4 (S q)-2*Z.of_nat q-10-Z.of_N (kap q) /\ cellsW (W0 q)=kap q.
Proof.
 intro H. destruct (W0_facts q H) as (_ & _ & _ & _ & _ & E).
 pose proof (UKg_W0 q H). pose proof (UKg_gen q H) as G. rewrite LpN_eq in G. lia.
Qed.
End lin3e364_cost.

Module lin3e483_gap.
Import lin3e35_kap lin3e36_res lin3e196_born lin3e38_lvk lin3e197_turn lin3e213_train lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap
 lin3e360_pair lin3e136_gap lin3e360_lower lin3e360_head lin3e483_price lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rebate ka i y j :=
 (Z.of_nat (gap4 ka (i+2) y j)-arriveV ka (i+2)-bk (baseE ka) 0)%Z.
Lemma amplify_difference (a b x y t z v:Z) :
 (0<=z -> 15*(a+t)=v-480*z*x-112 -> 15*(b+t)=v-480*z*y-112 ->
  200<=y-x -> 6400*z<=a-b /\ (4*(y-x)<=z -> a-b<=8*z*z))%Z.
Proof.
 intros P A B D.
 assert (G:(a-b=32*z*(y-x))%Z) by (ring_simplify in A; ring_simplify in B; ring_simplify; lia).
 rewrite G. split.
 - replace (6400*z)%Z with (32*z*200)%Z by ring. apply Z.mul_le_mono_nonneg_l;lia.
 - intros L. replace (32*z*(y-x))%Z with (8*z*(4*(y-x)))%Z by ring.
   apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma jump_amount ka i : 3<=ka -> i+3<=i0K ka ->
 let z:=p4 (P0K ka) in
 (6400*z<=arriveV ka i-arriveV ka (i+2) /\
  (arriveV ka i-arriveV ka (i+2)<=8*z*z))%Z.
Proof.
 intros K J z. destruct (strength_jump ka i K J) as (L & U).
 pose proof (four_pos (P0K ka)) as P.
 destruct (amplify_difference _ _ _ _ _ _ _ ltac:(exact (Z.lt_le_incl _ _ P)) (value_identity ka i) (value_identity ka (i+2)) L) as [A B].
 split;[exact A|]. exact (B U).
Qed.
Lemma rebate_bounds ka i c y j :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> j<=4 ->
 let z:=p4 (P0K ka) in
 (6000*z<=rebate ka i y j /\
   (4*rebate ka i y j<=p4 (baseE ka)))%Z.
Proof.
 intros K J B Y C z. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (sent_band ka i c K ltac:(lia) B) as S0.
 destruct (jump_amount ka i K J) as (D & F).
 pose proof (offset_upper ka (i+2) j K ltac:(lia) C) as U.
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (high_value ka i K ltac:(lia)) as V. rewrite fourS in V.
 assert (A:startCost ka=(64*p4 (P0K ka))%Z).
 { unfold startCost,PbK. rewrite !base_scale,fourS. ring. }
 pose proof (four_pos (S (baseE ka))).
 pose proof (shift_gap ka (i+2) j y K ltac:(lia) C ltac:(lia)) as G.
 pose proof (offh3 (baseE ka) 0 ltac:(lia)) as O. cbn [Z.of_nat] in O.
 pose proof (cw0_le (baseE ka-1) ltac:(unfold baseE;lia)).
 assert (X:p4 (baseE ka)=(64*z*z)%Z).
 { replace (baseE ka) with (3+(P0K ka+P0K ka)) by (unfold baseE;lia).
   rewrite !lin3e214_end.p4plus. change (p4 3) with 64%Z. unfold z. ring. }
 unfold offsetE in U. unfold rebate,bk.
 assert (M:(Z.of_nat (baseE ka)<=z)%Z) by (unfold baseE,z;lia).
 unfold z in *. split;[lia|].
 assert (W:(5000*p4 (P0K ka)<=8*p4 (P0K ka)*p4 (P0K ka))%Z) by (rewrite Z.mul_comm with (n:=5000%Z); rewrite (Z.mul_comm (8*p4 (P0K ka))%Z);apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
End lin3e483_gap.

Module lin3e364_offset.
Import lin3k_phi lin3e35_kap lin3e36_res lin3e196_balance lin3e136_gap lin3e196_short lin3e196_born lin3e205_collision lin3e205_fall lin3e205_arrival
 lin3e205_pair lin3e208_gaps lin3e89_arr lin3e197_turn lin3e213_train lin3e89_climb lin3e360_pair lin3e360_gap lin3e360_lower lin3e205_turn
 lin3e364_cost lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma offset_exact ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 let p:=P0K ka in
 offsetE ka i c= -strength ka i-14-2*p4 (S p)-8*Z.of_nat (Lp (p-1)).
Proof.
 intros H J F p. assert (C:(c<=4)%nat) by (rewrite (initial_charge _ _ H F);lia).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:(Z.of_nat u=startCost ka)%Z).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (B:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train _ _ _ _ H J C B) as G.
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) (proj1 B))) as L.
 pose proof (four_pos (S (P0K ka))).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (proj1 (old_word p ltac:(unfold p;lia))) as D.
 unfold p in D. rewrite kap_kapG,(kap3_P0K ka H) in D.
 unfold offsetE. fold u. unfold gap4,lin3e205_fall.spent,gdead,g3,lin3e205_turn.slack in G,L |- *.
 rewrite (initial_cost ka i H) in G,L |- *. rewrite (initial_charge _ _ H F) in G |- *.
 unfold p,pZ in *. lia.
Qed.
End lin3e364_offset.

Module lin3e484_cash.
Import lin3e21_res lin3e35_kap lin3e36_res lin3b1_jump lin3e35_hcr lin3e196_born lin3e213_train lin3e356_width lin3e205_arrival lin3e360_gap
 lin3e360_pair lin3e136_gap lin3e360_lower lin3e364_offset lin3e89_e83 lin3e89_arr lin3e484_width lin3e484_form lin3e364_cost lin3e89_dig lin3e83_law
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma old_offset ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 offsetE ka i c=2-room_at ka i.
Proof.
 intros K J B. pose proof (offset_exact ka i c K J B) as O. cbv zeta in O.
 rewrite (signal ka i K),fourS in O.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (p4_Lp (P0K ka-1)) as A. replace (S (P0K ka-1)) with (P0K ka) in A by lia.
 pose proof (p4_Lp (P0K ka)) as D. rewrite fourS in D.
 unfold room_at. rewrite LpN_eq. lia.
Qed.
Lemma old_bill ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*(arriveV ka i+p4 (S (baseE ka))+6*pZ ka+14)=fee15 ka i.
Proof.
 intros K J. pose proof (value_identity ka i) as V. cbv zeta in V.
 assert (F:fZ ka=16*p4 (P0K ka)).
 { rewrite fZ_pow by exact K. replace (P0K ka+2)%nat with (S (S (P0K ka))) by lia.
   rewrite <-p4_eq,!fourS. ring. }
 unfold fee15. rewrite F. rewrite (pre_value ka i K J) in V. fold (price_at ka i) in V.
 ring_simplify in V. ring_simplify. lia.
Qed.
Lemma old_backoff ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 15*(arriveV ka i+bk (baseE ka) 0-4)=fee15 ka i.
Proof.
 intros K J. rewrite <-(old_bill ka i K J). unfold bk.
 pose proof (offh3 (baseE ka) 0 ltac:(lia)) as A. cbn [Z.of_nat] in A.
 replace (baseE ka-1)%nat with (PK ka) by (unfold baseE,PK;lia).
 rewrite (proj2 (old_word (PK ka) ltac:(unfold PK;lia))), (kap_K ka K).
 unfold pZ. assert (showE:Z.of_nat (baseE ka)=2*Z.of_nat (P0K ka)+3) by (unfold baseE;lia).
 assert (R:Z.of_nat (PK ka)=2*Z.of_nat (P0K ka)+2) by (unfold PK;lia). lia.
Qed.
Theorem sent_identity ka i c :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 15*sentE ka i c=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J B.
 destruct (all_indices ka i K) as (A & N & _).
 pose proof (old_bill ka i K ltac:(lia)) as V.
 pose proof (gk_GK ka K i 1) as M. cbn [gk] in M. rewrite Nat.add_1_r in M.
 apply (f_equal Z.of_N) in M. rewrite N2Z.inj_add,N2Z.inj_mul in M.
 change (Z.of_N 16) with 16 in M.
 assert (F: fZ ka=4*(3*Z.of_N (LpN (P0K ka))+1)).
 { unfold fZ,wZ. rewrite <-(WWZ ka K),pow4_L. reflexivity. }
 unfold sentE,pair_width. rewrite (old_offset ka i c K J B),Nat2Z.inj_add,
   (generated_width ka i K ltac:(lia)),(generated_width ka (S i) K J).
 unfold room_at,eXK,dE,pK,dZK in *.
 assert (R:Z.of_nat (baseE ka)=2*pZ ka+3) by (unfold baseE,pZ;lia). unfold pZ in *. lia.
Qed.
End lin3e484_cash.

Module lin3e484_tag.
Import lin3e35_kap lin3e36_res lin3e196_born lin3e216_room lin3e354_birth lin3e360_gap lin3e360_pair lin3e89_climb lin3e483_gap lin3e483_uniform
 lin3e484_form lin3e364_cost lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_unit lin3e484_cash lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma early_source ka i :
 (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*early_amount ka i=sArr45 ka i+nArr15 ka i+90.
Proof.
 intros K J. assert (P:(1<=P0K ka)%nat) by (unfold P0K;lia).
 destruct (born (P0K ka) P) as (c & C & _).
 unfold early_amount. rewrite <-(birth_round _ _ P C). exact (sent_identity ka i c K J C).
Qed.
Theorem absolute_rem ka i r :
 (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*r=15*(early_amount ka i-2-room_at ka (i+2))-fee15 ka (i+2) ->
 KR (PK ka)+6-3*r=tokJ ka (i+2) 2 /\ r=remT ka (i+2) 2.
Proof.
 intros K J A. pose proof (early_source ka i K J) as E.
 destruct (all_indices ka (i+2) K) as (S1 & _ & T).
 pose proof (tok2_alg ka i ltac:(lia)) as M.
 replace (S (S i)) with (i+2)%nat in M by lia.
 assert (F:KR (PK ka)+6-3*r=tokJ ka (i+2) 2) by (rewrite KR_val by exact K;lia).
 split;[exact F|]. unfold remT. lia.
Qed.
Theorem retreat_rem ka i c y j :
 (3<=ka)%nat -> (i+3<=i0K ka)%nat ->
 birth_cost (P0K ka) c -> Z.of_nat y=sentE ka i c ->
 p4 (S (baseE ka))<=Z.of_nat y -> birth_cost (P0K ka) j ->
 rebate ka i y j=remT ka (i+2) 2 /\
 KR (PK ka)+6-3*rebate ka i y j=tokJ ka (i+2) 2.
Proof.
 intros K J C Y L B.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 pose proof (initial_charge ka _ K B).
 pose proof (shift_gap ka (i+2) j y K ltac:(lia) ltac:(lia) A) as D.
 pose proof (old_offset ka (i+2) j K ltac:(lia) B) as U. unfold offsetE in U.
 pose proof (old_backoff ka (i+2) K ltac:(lia)) as V.
 assert (T:Z.of_nat y=early_amount ka i).
 { unfold early_amount. rewrite <- (birth_round (P0K ka) c ltac:(unfold P0K;lia) C). exact Y. }
 apply and_comm. apply absolute_rem;[exact K|lia|]. unfold rebate. lia.
Qed.
End lin3e484_tag.

Module lin3e484_both.
Import lin3e35_kap lin3e36_res lin3e196_born lin3e36_resK lin3e213_train lin3e354_birth lin3e208_value lin3e360_gap lin3e89_e83 lin3e89_climb
 lin3e483_price lin3e483_uniform lin3e484_form lin3e89_tokj lin3e83_law lin3e92_inv lin3e92_crossz lin3e9_unit lin3e9_inv lin3e484_tag lin3e480_prices
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition amount ka i := (sArr45 ka i+nArr15 ka i+90)/15.
Lemma aligned_amount ka a nn : (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 amount ka (i0K ka+a)=tok1 ka (i0K ka+a).
Proof.
 intros K F A. pose proof (tok1_45 ka nn K F a A).
 destruct (arr_e83 ka a K) as (X & Y & _). unfold amount. lia.
Qed.
Lemma pre_amount ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 amount ka i=early_amount ka i /\ p4 (S (baseE ka))<=amount ka i.
Proof.
 intros K J. pose proof (early_source ka i K J).
 assert (P:(1<=P0K ka)%nat) by (unfold P0K;lia).
 destruct (born (P0K ka) P) as (c & B & _).
 pose proof (sent_band ka i c K J B) as A.
 rewrite (birth_round _ _ P B) in A. fold (early_amount ka i) in A.
 pose proof (high_value ka i K J). pose proof (four_pos (S (P0K ka))). unfold amount. lia.
Qed.
Lemma rem_amount ka i : (6<=ka)%nat -> (2<=i<=2*ka)%nat ->
 KR (PK ka)+6-3*remT ka i 2=tokJ ka i 2 /\ RangeZ (PK ka) (remT ka i 2).
Proof.
 intros K I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i 2) by (unfold expOK;lia).
 pose proof (tok_div3 ka H i 2 ltac:(lia) E).
 split;[lia|]. apply (rem_range ka H _ (tokJ ka i 2));[lia| |].
 - exact (proj1 (early_price ka i 2 K ltac:(lia) (proj2 I) E)).
 - exact (tok_ub ka H i 2 ltac:(lia) E).
Qed.
Lemma fee_rem ka i :
 (6<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*remT ka (i+2) 2=15*(amount ka i-2-room_at ka (i+2))-fee15 ka (i+2).
Proof.
 intros K J. assert (H:(3<=ka)%nat) by lia.
 assert (I:(2<=i+2<=2*ka)%nat) by (unfold i0K in J;pose proof (Nat.Div0.mul_div_le ka 2);lia).
 pose proof (proj1 (rem_amount ka (i+2) K I)) as D.
 pose proof (early_source ka i H J). rewrite (proj1 (pre_amount ka i H J)).
 destruct (all_indices ka (i+2) H) as (A & _ & T).
 pose proof (tok2_alg ka i ltac:(lia)) as U.
 replace (S (S i)) with (i+2)%nat in U by lia. rewrite KR_val in D by exact H. lia.
Qed.
End lin3e484_both.

Module lin3e484_pre.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e196_born lin3c3_marker lin3e205_turn
 lin3e38_lvk lin3e216_room lin3e213_train lin3e356_width lin3e354_birth lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap lin3e360_pair
 lin3e136_gap lin3e483_gap lin3e483_uniform lin3e92_inv lin3e484_tag lin3e484_both lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition before_child ka i l r :=
 cfgR (ls l [2;Z.to_nat (amount ka i)]) 2
  (lin3k_phi.enc (phiO (PK ka) (2*Lp (PK ka)-2)))
  (tc t1 *> [S0]^^(Z.to_nat (remT ka i 2)) *> mk6 *> r).
Theorem pre_pair ka i l r :
 3<=ka -> i+3<=i0K ka ->
 input ka (i+2) (Z.to_nat (amount ka i)) l r -[tm]->+
 before_child ka (i+2) l r.
Proof.
 intros K J.
 assert (P0:1<=P0K ka) by (unfold P0K;lia).
 destruct (born (P0K ka) P0) as (c & B & _).
 set (y:=Z.to_nat (amount ka i)).
 destruct (pre_amount ka i K ltac:(lia)) as (Y0 & L0).
 assert (Y:Z.of_nat y=sentE ka i c).
 { rewrite (birth_round _ _ P0 B). fold (early_amount ka i).
   unfold y. pose proof (four_pos (S (baseE ka))). lia. }
 assert (L:(p4 (S (baseE ka))<=Z.of_nat y)%Z) by lia.
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (Q:10<=P0K ka) by lia.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 destruct (lin3e205_pair.pair ka (i+2) y K ltac:(lia) A) as (j & X & n & Bj & C & Len & E & Path).
 pose proof (arrival_width _ _ _ _ _ _ Path) as W.
 destruct (rebate_bounds _ _ _ _ _ K J B Y C) as (D & U).
 set (q:=baseE ka). set (G:=gap4 ka (i+2) y j) in *.
 set (I:=(arriveV ka (i+2)-Z.of_nat G)%Z).
 set (g:=Z.to_nat (rebate ka i y j)).
 assert (P: q=S (PK ka)) by (unfold q,baseE,PK;lia).
 assert (H:10<=PK ka) by (unfold PK;lia).
 assert (F:(6000*p4 (P0K ka)<=Z.of_nat g /\ Z.of_nat g=rebate ka i y j)%Z)
   by (unfold g;pose proof (four_pos (P0K ka));lia).
 assert (M:Rep (K1,[0],q,I) X (N.of_nat G)).
 { split;[intro R;subst X;cbn in Len;lia|]. split;[exact Len|].
   split;[reflexivity|]. unfold I,Eh. cbn [hv]. lia. }
 assert (V:(12*Z.of_nat q<=arriveV ka (i+2))%Z).
 { pose proof (high_value ka (i+2) K ltac:(lia)) as T.
   pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as S0.
   rewrite <-p4_eq in S0. unfold q,baseE. lia. }
 assert (T:(I+bk q 0<=0)%Z).
 { unfold rebate in D. fold G q in D. unfold I. pose proof (four_pos (P0K ka)). lia. }
 assert (R:12*q<=G).
 { pose proof (offh3 q 0 ltac:(lia)). pose proof (four_pos (S q)). unfold bk,I in T. lia. }
 destruct (backoff K1 0 q I X (N.of_nat G) ltac:(discriminate) ltac:(clear - H P q;lia) M
  ltac:(unfold I;(clear - G V q;lia)) ltac:(clear - G R q;lia) ltac:(clear - I T q;lia)) as (_ & Step).
 destruct (Step l n (mk6 *> r)) as (t & Run & Price & _).
 assert (Val:Z.of_nat t=sentE ka (i+2) j).
 { pose proof (shift_gap ka (i+2) j y K ltac:(clear - J;lia) C A) as Eq.
   fold G in Eq. unfold sentE,offsetE. fold q. unfold I in Price.
   cbn [kT tlen tc length] in Price. lia. }
 assert (Nt:Z.to_nat (amount ka (i+2))=t).
 { rewrite (proj1 (pre_amount ka (i+2) K ltac:(clear - J;lia))). unfold early_amount.
   rewrite <-(birth_round _ _ P0 Bj),<-Val,Nat2Z.id. reflexivity. }
 pose proof (proj1 (retreat_rem ka i c y j K J B Y L Bj)) as Exact.
 eapply progress_evstep_trans;[exact (Path _ _)|].
 rewrite Nat2N.id in Run.
 assert (Eq:Z.to_nat (- (I + Z.of_nat 0 * p4 (S q) + bk q 0))=g).
 { unfold g,rebate,I. fold G q. f_equal. ring. }
 rewrite Eq in Run.
 replace (q-1) with (PK ka) in Run by (clear - Eq H I P g q y;lia).
 destruct (W0_facts (PK ka) ltac:(lia)) as (_ & _ & _ & E0 & _).
 unfold before_child,arrival4. rewrite E0,Nt,<-Exact. exact Run.
Qed.
End lin3e484_pre.

Module lin3e480_cost.
Import String lin3e36_resK lin3e35_kap lin3e213_train lin3e210_pair lin3e89_arr lin3e89_pop lin3e109_num lin3e83_law lin3e115_entry lin3e93_sweep.
Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma first_token ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+4<=nn)%nat ->
 0<=tok1 ka (i4K ka a)-2-roomK ka (a+2).
Proof.
 intros K F A.
 pose proof (low_room ka nn (a+2) K F ltac:(lia)) as R.
 pose proof (tok1_exact ka nn a K F ltac:(lia)) as T.
 destruct (pair_facts ka nn a K F ltac:(lia)) as (_ & _ & _ & _ & _ & M & _).
 assert (B:30*KzK ka a<=7*fZ ka) by (unfold fZ;lia).
 assert (P:16<=fZ ka) by exact (fZ_ge _ K).
 assert (Q:fZ ka=4*p4 (S (P0K ka))).
 { rewrite fZ_pow by exact K. rewrite <-fourS,p4_eq. f_equal. lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) ltac:(lia) B) as U.
 replace (fZ ka*(30*KzK ka a)) with (30*(fZ ka*KzK ka a)) in U by ring.
 replace (fZ ka*(7*fZ ka)) with (7*(fZ ka*fZ ka)) in U by ring.
 pose proof (Z.mul_le_mono_nonneg_l 16 _ (fZ ka) ltac:(lia) P).
 unfold i4K. unfold gZ,dZK,pZ in T. lia.
Qed.
End lin3e480_cost.

Module lin3e480_early.
Import String lin3e91_chain lin3e96_ind lin3e36_res lin3e36_resK lin3e35_kap lin3e35_hcr lin3e137_cnt.
Local Open Scope string_scope. Local Open Scope nat_scope.
Definition start_regular n gd R := DthAt (S n) (Fb1R (S n)) false gd R.
Lemma fits_open ka : 6<=ka -> 5<=i0K ka /\ fitsK ka 9.
Proof.
 intro K. pose proof (PZ ka ltac:(lia)).
 pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
 pose proof (pow4_lin ka). pose proof (Nat.div_mod ka 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). unfold fitsK,i0K,PbK. lia.
Qed.
Lemma align_open ka : 6<=ka ->
 (exists a, i0K ka+a=6) <-> ka<=9.
Proof.
 intro K. unfold i0K. pose proof (Nat.div_mod ka 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)).
 split;[intros [a A];lia|intro;exists (6-(ka/2+2));lia].
Qed.
End lin3e480_early.

Module lin3e484_aligned.
Import lin3r_rules lin3r_round lin3t_round lin3e35_kap lin3e36_res lin3c3_marker lin3e205_turn lin3e38_lvk lin3e36_resK lin3e213_train lin3e360_gap
 lin3e89_climb lin3e89_pop lin3e92_inv lin3e484_both lin3e484_pre lin3e9_unit lin3s3_fdesc lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem join_pair ka i a nn l r :
 6<=ka -> S i<=i0K ka -> i+2=i0K ka+a -> fitsK ka nn -> a+2<=nn ->
 input ka (i+2) (Z.to_nat (amount ka i)) l r -[tm]->+
 before_child ka (i+2) l r.
Proof.
 intros K J Eq F A. assert (H:3<=ka) by lia.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & B & T).
 pose proof (fee_rem ka i K J) as E.
 assert (I:2<=i+2<=2*ka) by (unfold i0K in J;pose proof (Nat.Div0.mul_div_le ka 2);lia).
 pose proof (proj2 (rem_amount ka (i+2) K I)) as (R & _).
 rewrite Eq in E,R |- *.
 change (15*remT ka (i0K ka+a) 2=
    15*(amount ka i-2-roomK ka a)-bA15 ka a)%Z in E.
 pose proof (proj2 (pre_amount ka i H J)) as L.
 pose proof (four_pos (S (baseE ka))).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (S (baseE ka)) ltac:(unfold baseE;lia)) as M.
 rewrite <-p4_eq in M.
 set (v:=Z.to_nat (amount ka i)).
 assert (D:(3<=v /\ Z.of_nat v=amount ka i)%nat) by (unfold v;lia).
 set (b:=bOf (S (PK ka)) s).
 set (g:=(N.to_nat b+Z.to_nat (remT ka (i0K ka+a) 2))%nat).
 assert (G:(Z.of_nat (v-2)=Z.of_nat g+roomK ka a)%Z) by (unfold g,b;lia).
 pose proof (pop_arr ka nn a l [2;v] [Tp] r (v-2) g (mk6 *> r) H F A
   ltac:(repeat constructor;lia) eq_refl (peel _ _ (proj1 D)) G) as Path.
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
End lin3e484_aligned.

Module lin3e484_front.
Import lin3r_rules lin3r_round lin3w_wipe lin3e36_res lin3e205_turn lin3e480_early lin3e484_both lin3e484_pre lin3e484_aligned lin3e212_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem before_next ka i l r :
 6<=ka -> S i<=i0K ka ->
 input ka (i+2) (Z.to_nat (amount ka i)) l r -[tm]->+
 before_child ka (i+2) l r.
Proof.
 intros K J. destruct (le_dec (i+3) (i0K ka)) as [H|H].
 - exact (pre_pair ka i l r ltac:(lia) H).
 - exact (join_pair ka i (i+2-i0K ka) 9 l r K J ltac:(lia)
    (proj2 (fits_open ka K)) ltac:(lia)).
Qed.
Lemma open_walk l t m r :
 walkS l [Z.to_N t] (N.of_nat (5+m)) r =
 lin3w_wipe.CHr l [2;Z.to_nat t] [Tp] ([S0]^^(m+3) *> r).
Proof.
 unfold walkS,lin3w_wipe.CHr. rewrite Nat2N.id.
 replace (5+m) with (S (S (m+3))) by lia.
 replace (Z.to_nat t) with (N.to_nat (Z.to_N t)) by lia. reflexivity.
Qed.
End lin3e484_front.

Module lin3e484_place.
Import lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e36_res lin3b1_jump lin3e17_val lin3e17_law lin3e38_lvk lin3e12_place lin3e216_room
 lin3e213_train lin3e361_train lin3e89_climb lin3e83_law lin3e92_inv lin3e9_unit lin3e9_inv lin3e484_both lin3e484_pre lin3e212_merge lin3e219_cost
 lin3s3_ret lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition charge_at ka i :=
 (KR (PK ka)-4*remT ka i 2+
   (8*Z.of_N (LpN (PK ka))-3*Z.of_nat (PK ka)-4))%Z.
Definition pair_paid ka i l w r :=
 walkS l [Z.to_N (tokJ ka i 2);Z.to_N (amount ka i)]
   (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Lemma long_price ka i m :
 6<=ka -> 2<=i<=2*ka -> (29*p4 (tailSize (PK ka))<=m)%Z ->
 let w:=Z.to_nat (m-1-charge_at ka i) in
 4096<=Z.to_nat m /\ (Z.of_nat (Z.to_nat m)-1=charge_at ka i+Z.of_nat w /\
  28*p4 (tailSize (PK ka))<=Z.of_nat w)%Z.
Proof.
 intros K J L w. pose proof (proj2 (rem_amount _ _ K J)) as [R _].
 assert (H:3<=ka) by lia.
 assert (C:(charge_at ka i<=44*p4 (PK ka))%Z).
 { pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
   rewrite <-p4_eq,fourS in U. unfold charge_at. lia. }
 pose proof (PZ ka H). pose proof (lZ ka H). set (q:=PK ka) in *.
 assert (B:10<=q) by (unfold q,PK;lia).
 pose proof (compare_p4 (S (S (S q))) (tailSize q) ltac:(unfold tailSize;lia)) as D.
 rewrite !fourS in D. pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold w. lia.
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem pay_child ka i l m w r :
 6<=ka -> 2<=i<=2*ka -> LandP (PK ka) (Z.to_N (remT ka i 2)) ->
 4096<=m -> (Z.of_nat m-1=charge_at ka i+Z.of_nat w)%Z ->
 before_child ka i l ([S0]^^(m+3) *> r) -[tm]->+ pair_paid ka i l w r.
Proof.
 intros K J D M W.
 set (P:=PK ka) in *. set (z:=Z.to_N (remT ka i 2)) in *.
 assert (B:1<=P) by (unfold P,PK;lia).
 destruct (e9_child P B z D) as (S1 & _ & Tok & Val & Run).
 pose proof (rem_amount ka i K J) as (E & R). destruct R as (L & _).
 fold P in L,E. rewrite <-(KR_KU P B) in Tok.
 assert (Ez:Z.of_N z=remT ka i 2) by (unfold z;lia).
 set (s1:=exS P z) in *. set (n1:=exN P z) in *.
 assert (Pl:placeB P s1 (N.of_nat (m+3)-4) = Some (N.of_nat w)).
 { apply (placeB_K ka);[(clear - K;lia)|exact S1|]. unfold charge_at in W. fold P in W. fold P. lia. }
 pose proof (e12_placeB P s1 n1 _ _ (ls l [2;Z.to_nat (amount ka i)]) r B Pl) as Q.
 rewrite dts_train in Q by exact B.
 specialize (Run (ls l [2;Z.to_nat (amount ka i)]) (N.of_nat (m+3)) r ltac:(clear - M;lia)).
 rewrite Nat2N.id in Run.
 replace (N.to_nat z) with (Z.to_nat (remT ka i 2)) in Run by lia.
 eapply evstep_progress_trans;[exact Run|].
 unfold pair_paid,walkS,trainS. fold P. rewrite Nat2N.id.
 change (btoks [Z.to_N (tokJ ka i 2); Z.to_N (amount ka i)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka i 2))]++[2;N.to_nat (Z.to_N (amount ka i))]).
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka i 2))) with
   (6+3*N.to_nat s1+N.to_nat n1) by (clear - E Ez P Tok Val n1 s1 z;lia).
 replace (N.to_nat (Z.to_N (amount ka i))) with (Z.to_nat (amount ka i)) by lia. exact Q.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e484_place.

Module lin3e485_landing.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e92_wok lin3e92_crossz lin3e485_word lin3e485_res lin3e92_inv lin3e484_both.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem early_landing ka i :
 10<=ka -> 8<=i -> 2*i<=ka+6 ->
 LandP (PK ka) (Z.to_N (remT ka i 2)).
Proof.
 intros K I B. set (m:=i-3). set (d:=ka-2*m).
 assert (D:d+2*m=ka) by (unfold d,m;lia).
 pose proof (digit_match ka d m K ltac:(unfold m;lia) D) as R.
 cbv zeta in R. replace (m+3) with i in R by (unfold m;lia).
 pose proof (proj2 (rem_amount ka i ltac:(clear - K;lia) ltac:(clear - D I K d m;lia))) as T.
 assert (V:(0<=remT ka i 2)%Z) by (destruct T;lia).
 apply (Wok_land _ _ _ _ (prefix_accept ka d m K D)).
 - rewrite Z2N.id by exact V. exact R.
 - rewrite Z2N.id by exact V. exact T.
Qed.
Theorem landing_both ka i :
 10<=ka -> 8<=i<=2*ka ->
 LandP (PK ka) (Z.to_N (remT ka i 2)).
Proof.
 intros K [L U]. destruct (le_dec (2*i) (ka+6)) as [B|B].
 - exact (early_landing _ _ K L B).
 - assert (V:valOK ka i 2).
   { unfold valOK,hS. destruct (Nat.odd ka) eqn:O;[lia|].
     assert (A:Nat.even ka=true) by (unfold Nat.odd in O;destruct (Nat.even ka);[reflexivity|discriminate]).
     apply Nat.even_spec in A. destruct A. lia. }
   pose proof (proj1 (rem_amount ka i ltac:(lia) ltac:(lia))) as R.
   pose proof (proj1 (lin3e480_prices.early_price ka i 2 ltac:(lia) ltac:(lia) U
      ltac:(unfold lin3e134_tok.expZ;lia))) as C.
   exact (proj2 (land_tok ka ltac:(lia) i 2 _ ltac:(lia) V C R)).
Qed.
End lin3e485_landing.

Module lin3e485_pair.
Import lin3r_rules lin3e16_res lin3e36_res lin3e78_old lin3e36_resK lin3e83_law lin3e92_crossz lin3e480_prices lin3e134_tok lin3e484_both
 lin3e212_merge lin3e484_front lin3e484_place lin3e485_landing lin3e362_place lin3e362_gate lin3e480_cost lin3e92_wok lin3e115_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma fits_early ka : 5<=ka -> fitsK ka (2*ka+4).
Proof.
 intro K. pose proof (lin3e36_res.lK_lin ka ltac:(lia)).
 pose proof (Pb_val ka ltac:(lia)). pose proof (Nat.Div0.mul_div_le ka 2).
 unfold fitsK,i0K. lia.
Qed.
Lemma early_cap ka i : 5<=ka -> 8<=i<=2*ka -> (capK ka<=tokJ ka i 2)%Z.
Proof.
 intros K I. destruct (le_dec 6 ka) as [H|H].
 - exact (proj1 (early_price ka i 2 H ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))).
 - assert (ka=5) by lia. subst ka. assert (i=8 \/ i=9 \/ i=10) by lia.
   destruct H0 as [->|[->| ->]];apply Z.leb_le;(lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end).
Qed.
Lemma ready_regular ka i a : 5<=ka -> 6<=i -> i+2<=2*ka -> i=i0K ka+a ->
 can_enter ka a.
Proof.
 intros K I J E.
 assert (A:i6K ka a=i+2) by (unfold i6K;lia).
 assert (M:2*(i+2)>=ka+7) by (unfold i0K in E;
    pose proof (Nat.div_mod ka 2 ltac:(lia));pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));lia).
 split;[exact (first_token ka (2*ka+4) a ltac:(lia) (fits_early _ K) ltac:(lia))|].
 rewrite A. split.
 - unfold valOK,hS. destruct (Nat.odd ka) eqn:O;[lia|].
   assert (B:Nat.even ka=true) by (unfold Nat.odd in O;destruct (Nat.even ka);[reflexivity|discriminate]).
   apply Nat.even_spec in B. destruct B. lia.
 - exact (early_cap ka (i+2) K ltac:(lia)).
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Theorem place_early ka i l m w r :
 5<=ka -> 6<=i -> i+2<=2*ka -> 4096<=m ->
 (Z.of_nat m-1=charge_at ka (i+2)+Z.of_nat w)%Z ->
 walkS (resN l [lin3e78_old.chk ka (i+2);lin3e78_old.chk ka (S (i+2))])
    [Z.to_N (amount ka i)] (N.of_nat (5+m)) r -[tm]->+
 pair_paid ka (i+2) l w r.
Proof.
 intros K I B M W. destruct (le_dec (S i) (i0K ka)) as [J|J].
 - assert (H:10<=ka) by (unfold i0K in J;pose proof (Nat.Div0.mul_div_le ka 2);lia).
   rewrite open_walk.
   eapply progress_trans;[exact (before_next ka i l _ ltac:(lia) J)|].
   exact (pay_child ka (i+2) l m w r ltac:(lia) ltac:(lia) (landing_both ka (i+2) H ltac:((clear - B I; lia))) M W).
 - set (a:=i-i0K ka).
   assert (T:i=i0K ka+a) by (unfold a;lia).
   assert (V:i+2=i0K ka+(a+2)) by lia.
   pose proof (fits_early ka K) as F. assert (H:3<=ka) by lia.
   pose proof (ready_regular ka i a K I ltac:(lia) T) as C.
   rewrite V in W |- *. unfold pair_paid.
   rewrite T,(aligned_amount ka a _ H F ltac:((clear - B I a; lia))),
     (aligned_amount ka (a+2) _ H F ltac:((clear - B I a; lia))).
   exact (place_two ka _ a m w l r H F ltac:(lia) C M W).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e485_pair.

Module lin3e486_wipe.
Import lin3r_rules lin3r_round lin3k_phi lin3w_wipe lin3w_episodes lin3d31_child lin3e13_turn lin3e16_res lin3e35_kap lin3e36_res lin3e78_old
 lin3e196_entry lin3e196_balance lin3e17_any lin3e136_gap lin3e196_spill lin3e196_born lin3c3_marker lin3t_lang lin3e51_wake lin3e197_turn
 lin3e204_marker lin3e205_fall lin3e205_four lin3e205_arrival lin3c2_coll lin3c2_phi lin3e205_turn lin3e205_collision lin3e205_pair lin3e93_sweep.
Local Open Scope nat_scope.
Definition wipe_to ka i u l r dst :=
 forall Ktop W0 r0, Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ktop W0)) r0=[S0]^^(u-2) *> mk6 *> r ->
 lin3w_wipe.CHr (resN l [lin3e78_old.chk ka i;lin3e78_old.chk ka (S i)]) Ktop W0 r0 -[tm]->+ dst.
Theorem turn_wipe ka i u l r :
 3<=ka -> i<=i0K ka -> (lin3e93_sweep.p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 wipe_to ka i u l r (facing ka i u l r).
Proof.
 intros H I D.
 pose proof (p4_Lp (P0K ka)) as P. pose proof (far_room ka i H I) as F.
 unfold PbK in D. rewrite !base_scale in D.
 assert (U:6<=u) by lia.
 destruct (fresh_E ka i H I) as [L E].
 destruct (fresh_bounds ka i H I) as [A B].
 destruct (spill (PbK ka) (fresh ka i) (u-6) (base l (token ka (S i))) (chK (snd (lin3e78_old.chk ka (S i))))
   (3+token ka i) (mk6 *> r) L ltac:(unfold PbK;lia) ltac:(lia) ltac:(lia))
   as (v & g & V & G & R).
 rewrite E in V,G.
 assert (J:1<=v) by (unfold sent in V;lia).
 intros Ktop W0 r0 HK HW HR.
 eapply evstep_progress_trans;[apply (chunk_walk (resL l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))))
   (token ka i) (snd (lin3e78_old.chk ka i)) Ktop W0 r0 HK HW)|].
 rewrite HR. replace (u-2) with (4+(u-6)) by lia. rewrite zeros_split.
 eapply progress_trans; [apply thaw;apply birth|].
 eapply progress_trans;[exact R|].
 eapply evstep_progress_trans; [apply (chunk_walk l (token ka (S i)) (snd (lin3e78_old.chk ka (S i))) [] (repeat Tp (S (3+v))) _
      (Forall_nil _) eq_refl)|].
 change (lin3w_episodes.fw [] ?w) with w. rewrite rs_tl0_rep.
 replace (3+v) with (4+Z.to_nat (bridgeGap ka i)) by (unfold bridgeGap;lia).
 rewrite zeros_split. unfold facing,suffix.
 replace (Z.to_nat (slack ka i u)) with g by (unfold slack;lia).
 apply thaw. apply birth.
Qed.
Theorem collision_wipe ka i u :
 3<=ka -> S i<=i0K ka -> (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists X n h b K c, opening_data ka i X n h b K c /\
  (9*p4 (S (P0K ka))<=Z.of_nat (g3 ka i u c))%Z /\
  forall l r, wipe_to ka i u l r
   (launch (P0K ka) (below l n h b K) (g3 ka i u c) (mk6 *> r)).
Proof.
 intros H I U.
 destruct (contact_any _ _ H I) as (X & n & h & A & F).
 destruct (spawn ka i X n h H I A) as (b & K & c & C & B & M & T & _).
 exists X,n,h,b,K,c. split;[exact (conj A (conj C (conj B (conj M T))))|].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) U)) as L.
 pose proof (p4_Lp (P0K ka)). pose proof (Lp_pos (P0K ka)).
 split;[unfold g3;lia|].
 intros l r Xs W0 r0 HK HW HR. eapply progress_trans;[exact (turn_wipe ka i u l r H ltac:(lia) U Xs W0 r0 HK HW HR)|].
 eapply evstep_progress_trans;[apply F|].
 assert (P:1<=P0K ka) by (unfold P0K;lia).
 unfold birth_cost in C. rewrite (Vpl_head _ P) in C.
 pose proof (lin3c2_coll7 (keyE h) l n _ _ _ _ _ _ _ _
    ([S0]^^(g3 ka i u c) *> mk6 *> r) M C) as Y.
 destruct A as (_ & _ & _ & _ & _ & Z).
 rewrite frozen_ls',keyE_T,keyE_g in Y by lia.
 unfold suffix. rewrite WOv_D7. unfold PbK. rewrite (Vpl_head _ P).
 replace (Z.to_nat (slack ka i u)) with (c+g3 ka i u c) by (unfold g3;lia).
 rewrite zeros_split. exact Y.
Qed.
Theorem pair_wipe ka i u : 3<=ka -> S i<=i0K ka ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u)%Z ->
 exists c X n, birth_cost (P0K ka) c /\ c<=4 /\
 length X=2*P0K ka+3 /\ Ew X=arriveV ka i /\
 forall l r, wipe_to ka i u l r (arrival4 ka i u c X n l r).
Proof.
 intros H J U.
 destruct (collision_wipe ka i u H J U) as (Y & j & a & b & K & c & O & G & C).
 pose proof O as (_ & Cost & Small & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (P:10<=P0K ka) by lia.
 destruct (fall _ _ P G) as (_ & _ & R).
 destruct (wake4 _ _ _ _ _ _ _ _ H J O) as (W & g & k & M & _ & _ & A).
 destruct (arrive _ _ _ _ H J M) as (X & t & L & V & T).
 exists c,X,(3*t+(3*k+(3+j))). split;[exact Cost|]. split;[exact Small|].
 split; [exact L|]. split;[exact V|].
 intros l r Xs W0 r0 HK HW HR. eapply progress_evstep_trans;[exact (C _ r Xs W0 r0 HK HW HR)|]. eapply evstep_trans;[apply R|].
 eapply evstep_trans;[apply A|].
 specialize (T l (3*k+(3+j)) ([S0]^^(gap4 ka i u c) *> mk6 *> r)).
 unfold restE. replace (dts (P0K ka)) with (6*Lp (P0K ka-1)::dts (P0K ka-1)) in T.
 - exact T.
 - destruct (P0K ka);[lia|]. cbn [Nat.sub]. rewrite Nat.sub_0_r. reflexivity.
Qed.
End lin3e486_wipe.

Module lin3e486_back.
Import lin3r_round lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e196_born lin3c3_marker lin3e205_turn lin3e38_lvk lin3e216_room
 lin3e213_train lin3e356_width lin3e354_birth lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap lin3e483_gap
 lin3e483_uniform lin3e484_tag lin3e484_both lin3e486_wipe lin3e484_pre lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem pre_wipe ka i l r :
 3<=ka -> i+3<=i0K ka ->
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J.
 assert (P0:1<=P0K ka) by (unfold P0K;lia).
 destruct (born (P0K ka) P0) as (c & B & _).
 set (y:=Z.to_nat (amount ka i)).
 destruct (pre_amount ka i K ltac:(lia)) as (Y0 & L0).
 assert (Y:Z.of_nat y=sentE ka i c).
 { rewrite (birth_round _ _ P0 B). fold (early_amount ka i).
   unfold y. pose proof (four_pos (S (baseE ka))). lia. }
 assert (L:(p4 (S (baseE ka))<=Z.of_nat y)%Z) by lia.
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (Q:10<=P0K ka) by lia.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 destruct (pair_wipe ka (i+2) y K ltac:(lia) A) as (j & X & n & Bj & C & Len & E & Path).
 assert (Small:3<=y).
 { pose proof (lin3e38_lvk.p4_lin (S (baseE ka)) ltac:(unfold baseE;lia)) as Z.
   rewrite <-p4_eq in Z. unfold baseE in *. lia. }
  pose proof (arrival_width _ _ _ _ _ _ (fun l r => Path l r [2;y] [Tp] r
   ltac:(repeat constructor;lia) eq_refl (peel _ _ Small))) as W.
 destruct (rebate_bounds _ _ _ _ _ K J B Y C) as (D & U).
 set (q:=baseE ka). set (G:=gap4 ka (i+2) y j) in *.
 set (I:=(arriveV ka (i+2)-Z.of_nat G)%Z).
 set (g:=Z.to_nat (rebate ka i y j)).
 assert (P: q=S (PK ka)) by (unfold q,baseE,PK;lia).
 assert (H:10<=PK ka) by (unfold PK;lia).
 assert (F:(6000*p4 (P0K ka)<=Z.of_nat g /\ Z.of_nat g=rebate ka i y j)%Z)
   by (unfold g;pose proof (four_pos (P0K ka));lia).
 assert (M:Rep (K1,[0],q,I) X (N.of_nat G)).
 { split;[intro R;subst X;cbn in Len;lia|]. split;[exact Len|].
   split;[reflexivity|]. unfold I,Eh. cbn [hv]. lia. }
 assert (V:(12*Z.of_nat q<=arriveV ka (i+2))%Z).
 { pose proof (high_value ka (i+2) K ltac:(lia)) as T.
   pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as S0.
   rewrite <-p4_eq in S0. unfold q,baseE. lia. }
 assert (T:(I+bk q 0<=0)%Z).
 { unfold rebate in D. fold G q in D. unfold I. pose proof (four_pos (P0K ka)). lia. }
 assert (R:12*q<=G).
 { pose proof (offh3 q 0 ltac:(lia)). pose proof (four_pos (S q)). unfold bk,I in T. lia. }
 destruct (backoff K1 0 q I X (N.of_nat G) ltac:(discriminate) ltac:(clear - H P q;lia) M
  ltac:(unfold I;(clear - G V q;lia)) ltac:(clear - G R q;lia) ltac:(clear - I T q;lia)) as (_ & Step).
 destruct (Step l n (mk6 *> r)) as (t & Run & Price & _).
 assert (Val:Z.of_nat t=sentE ka (i+2) j).
 { pose proof (shift_gap ka (i+2) j y K ltac:(lia) C A) as Eq.
   fold G in Eq. unfold sentE,offsetE. fold q. unfold I in Price.
   cbn [kT tlen tc length] in Price. lia. }
 assert (Nt:Z.to_nat (amount ka (i+2))=t).
 { rewrite (proj1 (pre_amount ka (i+2) K ltac:(clear - J;lia))). unfold early_amount.
   rewrite <-(birth_round _ _ P0 Bj),<-Val,Nat2Z.id. reflexivity. }
 pose proof (proj1 (retreat_rem ka i c y j K J B Y L Bj)) as Exact.
 intros Xs W0 r0 HK HW HR.
 eapply progress_evstep_trans;[exact (Path _ r Xs W0 r0 HK HW HR)|].
 rewrite Nat2N.id in Run.
 assert (Eq:Z.to_nat (- (I + Z.of_nat 0 * p4 (S q) + bk q 0))=g).
 { unfold g,rebate,I. fold G q. f_equal. ring. }
 rewrite Eq in Run.
 replace (q-1) with (PK ka) in Run by (clear - Eq H I P Small g q y;lia).
 destruct (W0_facts (PK ka) ltac:(lia)) as (_ & _ & _ & E0 & _).
 unfold before_child,arrival4. rewrite E0,Nt,<-Exact. exact Run.
Qed.
End lin3e486_back.

Module lin3e486_align.
Import lin3t_round lin3e35_kap lin3e36_res lin3c3_marker lin3e38_lvk lin3e36_resK lin3e360_gap lin3e89_e83 lin3e89_climb lin3e89_pop lin3e484_form
 lin3e89_tokj lin3e83_law lin3e92_inv lin3e484_tag lin3e484_both lin3e484_pre lin3e9_unit lin3s3_fdesc lin3e486_wipe lin3e486_back lin3e485_pair
 lin3e115_e2 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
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
End lin3e486_align.

Module lin3e486_front.
Import lin3r_rules lin3r_round lin3w_episodes lin3e16_res lin3e35_kap lin3e78_old lin3c3_marker lin3e89_tokj lin3e83_law lin3e92_inv lin3e484_both
 lin3e484_pre lin3e9_unit lin3e486_align lin3e486_land lin3e13_turn lin3e212_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition two_in ka i l :=
 resN l [lin3e78_old.chk ka (i+2);lin3e78_old.chk ka (S (i+2))].
Theorem front_two ka i l Y k r :
 6<=ka -> i+2<=2*ka -> (2<=Y)%N ->
 walkS (two_in ka i l) [Y;Z.to_N (amount ka i)] (N.of_nat (k+2)) r -[tm]->+
 before_child ka (i+2) l ([S0]^^(N.to_nat (Y-2)) *> mk6 *> [S0]^^k *> r).
Proof.
 intros K J B. set (X:=Z.to_N (amount ka i)).
 pose proof (proj1 (amount_full ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) [X;Y]) by (unfold X;repeat constructor;lia).
 rewrite (walkS_chr _ _ (N.of_nat (k+2)) _ k ltac:(lia)).
 apply (wipe_next ka i l _ K J [2;N.to_nat Y;2;N.to_nat X] (repeat Tp (S k)) r ltac:(unfold X;repeat constructor;lia) eq_refl).
 pose proof (e13_trail [] X [Y] (repeat Tp (S k)) r (Forall_nil _) eq_refl D) as L.
 change (lin3w_episodes.fw [] ?w) with w in L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite rs_tl0_rep in L. exact L.
Qed.
Lemma third_gap ka i : 6<=ka -> 8<=i -> i+2<=2*ka ->
 (remT ka (i+2) 3=tokJ ka i 2-6+4*remT ka (i+2) 2-KR (PK ka))%Z.
Proof.
 intros K I J.
 pose proof (proj1 (rem_amount ka (i+2) K ltac:(lia))) as E.
 pose proof (proj1 (rem_amount3 ka (i+2) K ltac:(lia))) as F.
 pose proof (trail_law ka (i+2) _ 1 2 _ (le_n 2) ltac:(lia) E) as T.
 replace (i+2-2) with i in T by lia.
 apply (f_equal (fun l=>nth 1 l 0%Z)) in T.
 change (KR (PK ka)+6-3*(tokJ ka i 2-6+4*remT ka (i+2) 2-KR (PK ka))=tokJ ka (i+2) 3)%Z in T.
 lia.
Qed.
End lin3e486_front.

Module lin3e364_value.
Import lin3t_round lin3b1_jump lin3r20_round lin3e82_word lin3e136_gap lin3e190_merge lin3e208_marker lin3e213_train lin3e214_end lin3e9_inv
 lin3e361_train lin3e361_end lin3e361_merge lin3e362_count lin3e364_cost lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_ledger q g : (1<=q)%nat -> kap q=(N.of_nat q+2)%N ->
 let x:=p4 q in let z:=shift0 (headI q g) in
 15*independent q g=15*Z.of_nat g+45*Z.of_nat q+109+
  x*(160-1920*(z+2)+4096*x+7680*x).
Proof.
 intros H K x z. destruct (old_word q H) as (_ & W). rewrite K in W.
 pose proof (mass_formula (S q)) as M. unfold trainMass in M.
 pose proof (trv_formula (S q) z) as V. unfold z in V. fold (tailI q g) in V.
 rewrite fourS in V,M. fold x in V,M.
 assert (T:p4 (tailSize q)=4*x*x) by (unfold tailSize;rewrite p4plus,fourS;unfold x;ring).
 unfold independent,valueE,trainBill. rewrite T,cl_P by (discriminate||reflexivity).
 unfold lin3e190_merge.bias,lin3e190_merge.normal,sizeE,tailSize.
 cbn [baseF hc kT tlen tc length]. destruct (W0_facts q H) as (_ & L & _).
 unfold z. ring_simplify in V. ring_simplify. lia.
Qed.
End lin3e364_value.

Module lin3e485_same.
Import lin3e35_kap lin3e36_res lin3e196_born lin3e354_birth lin3e360_head lin3e89_climb lin3e89_pop lin3e483_uniform lin3e92_inv lin3e480_early
 lin3e484_both lin3e362_count.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition gap_at_six ka := Z.to_nat (remT ka 6 2).
Definition start_count ka := independent (PK ka) (gap_at_six ka).
Lemma regular_gap ka a c :
 6<=ka -> i0K ka+a=6 -> birth_cost (P0K ka) c ->
 creditA ka 4 a c=remT ka 6 2.
Proof.
 intros K E C. pose proof (proj1 (fits_open ka K)) as J.
 pose proof (fee_rem ka 4 K J) as L.
 replace (4+2) with (i0K ka+a) in L by lia.
 change (15*remT ka (i0K ka+a) 2=15*(amount ka 4-2-roomK ka a)-bA15 ka a)%Z in L.
 rewrite (proj1 (pre_amount ka 4 ltac:(lia) J)) in L.
 unfold early_amount in L. rewrite <-(birth_round (P0K ka) c ltac:(unfold P0K;lia) C) in L.
 unfold creditA. rewrite <-E. lia.
Qed.
End lin3e485_same.

Module lin3e485_clock.
Import lin3e35_kap lin3e17_law lin3e213_train lin3e361_train lin3e364_cost lin3e89_tokj lin3e83_law lin3e92_inv lin3e92_crossz lin3e484_both
 lin3e484_place lin3e485_same lin3e364_value lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition left_over ka i := (KRv ka+6-tokJ ka i 2)/3.
Definition clock_at ka :=
 let q:=PK ka in let x:=4^Z.of_nat q in let g:=left_over ka 6 in
 let v:=4*x-3*Z.of_nat q-12-g in
 let z:=v+(if Nat.even (Z.to_nat ((-v) mod 4)) then 0 else 6) in
 (15*g+45*Z.of_nat q+109+x*(160-1920*(z+2)+11776*x))/15.
Definition price_at_pair ka i :=
 let q:=PK ka in
 KRv ka-4*left_over ka i+8*((4^Z.of_nat (S q)-1)/3)-3*Z.of_nat q-4.
Definition reserve10 ka := Z.to_nat (clock_at ka-1-price_at_pair ka 8).
Lemma balance_num ka i : (3<=ka)%nat -> left_over ka i=remT ka i 2.
Proof. intro K. unfold left_over,remT. rewrite KRv_eq by exact K. reflexivity. Qed.
Lemma charge_num ka i : (3<=ka)%nat -> price_at_pair ka i=charge_at ka i.
Proof.
 intro K. unfold price_at_pair,charge_at. rewrite (balance_num _ _ K),KRv_eq by exact K.
 pose proof (lin3e17_law.LpN_Z (PK ka)). lia.
Qed.
Lemma clock_div I g q x z :
 15*I=15*g+45*q+109+x*(160-1920*(z+2)+4096*x+7680*x) ->
 (15*g+45*q+109+x*(160-1920*(z+2)+11776*x))/15=I.
Proof.
 intro T. rewrite <- (Z.div_mul I 15 ltac:(lia)) at 1.
 f_equal. ring_simplify in T. ring_simplify. lia.
Qed.
Theorem counter_num ka : (6<=ka)%nat -> clock_at ka=start_count ka.
Proof.
 intro K. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj2 (rem_amount ka 6 K ltac:(lia))) as (L & _).
 pose proof (kap_K ka H) as B.
 assert (Q:(1<=PK ka)%nat) by (unfold PK;lia).
 pose proof (train_ledger (PK ka) (gap_at_six ka) Q B) as T.
 assert (E:Z.of_nat (gap_at_six ka)=remT ka 6 2) by (unfold gap_at_six;lia).
 assert (J:headI (PK ka) (gap_at_six ka)=
   4*4^Z.of_nat (PK ka)-3*Z.of_nat (PK ka)-12-remT ka 6 2).
 { unfold headI. rewrite (proj1 (old_word _ Q)),B,E,fourS,p4_eq. lia. }
 cbv zeta in T. rewrite E,J,!p4_eq in T.
 unfold clock_at,start_count. rewrite (balance_num _ _ H). cbv zeta.
 exact (clock_div _ _ _ _ _ T).
Qed.
Lemma payment ka : (6<=ka)%nat ->
 29*p4 (tailSize (PK ka))<=start_count ka ->
 (4096<=Z.to_nat (start_count ka))%nat /\
 Z.of_nat (Z.to_nat (start_count ka))-1=charge_at ka 8+Z.of_nat (reserve10 ka) /\
 28*p4 (tailSize (PK ka))<=Z.of_nat (reserve10 ka).
Proof.
 intros K L. unfold reserve10. rewrite (counter_num _ K),charge_num by lia.
 exact (long_price ka 8 _ K ltac:(lia) L).
Qed.
End lin3e485_clock.

Module lin3e487_gap.
Import lin3e35_kap lin3e36_res lin3e17_law lin3e38_lvk lin3e213_train lin3e89_tokj lin3e83_law lin3e92_inv lin3e92_crossz lin3e480_prices lin3e134_tok
 lin3e484_both lin3e219_cost lin3e484_place lin3e362_count lin3e485_same lin3e485_clock lin3e35_wok lin3e486_land lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma gap_jump ka : (6<=ka)%nat ->
 Z.of_nat (gap_at_six ka)+5*Z.of_nat (PK ka)+22<=remT ka 10 3.
Proof.
 intro K. destruct (rem_amount ka 6 K ltac:(lia)) as (E & V & _).
 pose proof (proj1 (rem_amount3 ka 10 K ltac:(lia))) as F.
 destruct (Yq_form ka 6 2 ltac:(lia) ltac:(lia)) as (x & X & _).
 destruct (Yq_form ka 10 3 ltac:(lia) ltac:(lia)) as (y & Y & _).
 rewrite (tokJ_5 _ _ _ _ X) in E. rewrite (tokJ_5 _ _ _ _ Y) in F.
 assert (D:20*Z.of_nat (PK ka)+100<=y-x).
 { pose proof (P_l ka). pose proof (uK_l ka ltac:(lia)).
   unfold Yq,cqK in X,Y. rewrite !p2_pow in X,Y.
   change (1479*(87+30*lin3e83_law.uK ka)*1*262144=5*x+2) in X.
   change (1479*(87+30*lin3e83_law.uK ka)*1021*67108864=5*y+2) in Y.
   lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (y-x) ltac:(lia) (Bq_pos ka)) as U.
 unfold gap_at_six. rewrite Z2Nat.id by lia.
 ring_simplify in U. ring_simplify in E. ring_simplify in F. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma price_positive ka : (6<=ka)%nat -> 0<=charge_at ka 8.
Proof.
 intro K. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj1 (early_price ka 8 2 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as D.
 rewrite (capK_L ka H) in D.
 pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;pose proof (PZ ka H);pose proof (lZ ka H);lia)) as X.
 rewrite <-p4_eq,fourS in U. rewrite <-p4_eq in X. unfold charge_at,remT. lia.
Qed.
Lemma reserve_formula ka : (6<=ka)%nat ->
 reserve10 ka=Z.to_nat (independent (PK ka) (gap_at_six ka)-1-charge_at ka 8).
Proof. intro K. unfold reserve10. rewrite counter_num,charge_num by lia. reflexivity. Qed.
End lin3e487_gap.

Module lin3e486_cross.
Import lin3r_rules lin3r_round lin3e35_kap lin3b1_jump lin3c3_marker lin3e83_law lin3e92_inv lin3e92_crossz lin3e9_inv lin3e480_prices lin3e134_tok
 lin3e484_both lin3e9_unit lin3e486_land lin3e485_landing lin3e20_asc lin3e212_merge lin3e92_wok lin3s3_ret lin3e486_front.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition kept_at ka i := [Z.to_N (tokJ ka i 2);Z.to_N (amount ka i)].
Definition crossed_at ka i l k r :=
 let P:=PK ka in let t:=Z.to_N (remT ka i 3) in
 Arr l (kept_at ka i) P (exS P t) (exN P t) (N.of_nat k-4) r.
Lemma both_landings ka j : (6<=ka)%nat -> (10<=j<=2*ka)%nat ->
 LandP (PK ka) (Z.to_N (remT ka j 2)) /\ LandP (PK ka) (Z.to_N (remT ka j 3)).
Proof.
 intros K J. destruct (le_dec 10 ka) as [H|H].
 - split;[apply landing_both|apply landing_both3];lia.
 - assert (A:(hS ka<=12)%nat).
   { unfold hS. destruct (Nat.odd ka) eqn:O;[lia|].
     assert (D:Nat.even ka=true) by (unfold Nat.odd in O;destruct (Nat.even ka);[reflexivity|discriminate]).
     apply Nat.even_spec in D. destruct D. lia. }
   assert (L:forall t, (2<=t<=3)%nat -> LandP (PK ka) (Z.to_N (remT ka j t))).
   { intros t T. assert (B:(3<=ka)%nat) by lia.
     pose proof (tok_div3 ka B j t ltac:(lia) ltac:(unfold expOK;lia)).
     exact (proj2 (land_tok ka B j t (remT ka j t) ltac:(lia) ltac:(unfold valOK;lia)
        (proj1 (early_price ka j t K T (proj2 J) ltac:(unfold expZ;lia))) ltac:(lia))). }
   split;apply L;lia.
Qed.
Theorem cross_two ka i l k r :
 (6<=ka)%nat -> (8<=i)%nat -> (i+2<=2*ka)%nat -> (4096<=k)%nat ->
 let j:=(i+2)%nat in let P:=PK ka in let t:=remT ka j 3 in
 let s:=exS P (Z.to_N t) in let n:=exN P (Z.to_N t) in
 0<=t /\ (s<=2*LpN (S P))%N /\ 3*Z.of_N s+Z.of_N n=KR P-3*t /\
 Z.of_N (bOf (S P) s)=KR P-4*t /\
 walkS (two_in ka i l) (kept_at ka i) (N.of_nat (k+2)) r -[tm]->+
 crossed_at ka j l k r.
Proof.
 intros K I J B j P t s n.
 assert (H:(6<=ka)%nat) by lia.
 assert (A:(10<=j<=2*ka)%nat) by (unfold j;lia).
 pose proof (proj1 (early_price ka i 2 H ltac:(clear;lia) ltac:(clear - J;lia) ltac:(unfold expZ;(clear - I;lia)))) as C.
 pose proof (capK_big ka ltac:(lia)) as D.
 set (Y:=Z.to_N (tokJ ka i 2)).
 assert (V:4098<=Z.of_N Y /\ Z.of_N Y=tokJ ka i 2) by (unfold Y;lia).
 pose proof (front_two ka i l Y k r H J ltac:(clear - V Y;lia)) as Run.
 set (u:=remT ka j 2). set (z:=Z.to_N u).
 assert (Q:(1<=P)%nat) by (unfold P,PK;lia).
 destruct (rem_amount ka j H ltac:(clear - A j;lia)) as (E & [U _]).
 fold u in E,U. fold P in E.
 assert (Z:Z.of_N z=u) by (unfold z;lia).
 destruct (e9_child P Q z (proj1 (both_landings ka j K A))) as (S1 & _ & T & Hb & Step).
 set (L:=ls l [2;Z.to_nat (amount ka j)]%nat).
 specialize (Step L (Y-2)%N (mk6 *> [S0]^^k *> r) ltac:(clear - C D V Y;lia)).
 replace (N.to_nat z) with (Z.to_nat u) in Step by lia.
 rewrite <- (KR_KU _ Q) in T.
 set (a:=exS P z) in *. set (b:=exN P z) in *.
 set (G:=(Y-2-4)%N) in *.
 pose proof (third_gap ka i H I J) as F. fold j P t u in F.
 destruct (proj2 (rem_amount3 ka j H ltac:(lia))) as (LB & _). fold t in LB. assert (T0:0<=t) by (clear - C D LB V Y t;lia).
 assert (E3:(G-bOf (S P) a)%N=Z.to_N t) by (unfold G;(clear - C D F Hb P V Y Z a t u z;lia)).
 pose proof (proj2 (both_landings ka j K A)) as Land. fold P t in Land. rewrite <-E3 in Land.
 destruct (e9_unit P Q a b G (N.of_nat k) L r S1 ltac:(unfold G;(clear - C D E3 F G Hb LB P T0 V Y Z a t u z;lia)) Land ltac:(clear - B;lia))
   as (S2 & _ & T2 & Hb2 & Step2).
 rewrite E3 in S2,T2,Hb2,Step2. rewrite Z2N.id in T2,Hb2 by exact T0.
 fold s n in S2,T2,Hb2,Step2. rewrite <-(KR_KU _ Q) in T2.
 split;[exact T0|]. split;[exact S2|]. split;[(clear - C D E3 F G Hb Hb2 P T2 V Y Z a n s t u z;lia)|]. split;[exact Hb2|].
 eapply progress_evstep_trans;[exact Run|].
 eapply evstep_trans;[exact Step|]. rewrite Nat2N.id in Step2.
 unfold crossed_at,kept_at,Arr. fold P t s n.
 change (btoks [Z.to_N (tokJ ka j 2); Z.to_N (amount ka j)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka j 2))]++[2;N.to_nat (Z.to_N (amount ka j))])%nat.
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka j 2))) with
   (6+3*N.to_nat a+N.to_nat b)%nat by (clear - C D E E3 F G Hb Hb2 P T V Y Z a b j s t u z;lia).
 replace (N.to_nat (Z.to_N (amount ka j))) with (Z.to_nat (amount ka j)) by lia.
 exact Step2.
Qed.
End lin3e486_cross.

Module lin3e490_extra.
Import lin3r_rules lin3r_round lin3w_wipe lin3w_episodes lin3c3_marker lin3e83_law lin3e92_crossz lin3e9_inv lin3e480_prices lin3e134_tok
 lin3e484_both lin3e484_pre lin3e486_front lin3e486_cross lin3s3_ret lin3e13_turn lin3e486_align.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition after_train_in ka i l k r :=
 lin3w_wipe.CHr (ls (two_in ka i l) (btoks (kept_at ka i))) [2;k+2] [Tp] r.
Theorem extra_token ka i l k r :
 6<=ka -> 8<=i -> i+2<=2*ka ->
 let Y:=Z.to_N (tokJ ka i 2) in
 after_train_in ka i l k r -[tm]->+
 before_child ka (i+2) l ([S0]^^(N.to_nat (Y-2)) *> mk6 *> [S0]^^k *> mk6 *> r).
Proof.
 intros K I J Y. set (X:=Z.to_N (amount ka i)).
 pose proof (proj1 (amount_full ka i K J)) as A.
 pose proof (proj1 (early_price ka i 2 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as C.
 pose proof (capK_big ka ltac:(lia)) as D.
 assert (B:Forall (fun x=>(2<=x)%N) [X;Y;N.of_nat (k+2)]) by (unfold X,Y;repeat constructor;lia).
 pose proof (e13_trail [] X [Y;N.of_nat (k+2)] [Tp] r (Forall_nil _) eq_refl B) as L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 change (rs (tl0 (lin3w_episodes.fw [2;N.to_nat (N.of_nat (k+2));2;N.to_nat Y;2;N.to_nat X] [Tp])) r=
   [S0]^^(Z.to_nat (amount ka i)-2) *> mk6 *> [S0]^^(N.to_nat (Y-2)) *> mk6 *>
   [S0]^^(N.to_nat (N.of_nat (k+2)-2)) *> mk6 *> r) in L.
 rewrite Nat2N.id in L. replace (N.to_nat (N.of_nat (k+2)-2)) with k in L by lia.
 pose proof (wipe_next ka i l _ K J [2;k+2;2;N.to_nat Y;2;N.to_nat X] [Tp] r
   ltac:(unfold X,Y;repeat constructor;lia) eq_refl L) as Run.
 unfold lin3w_wipe.CHr in Run.
 change [2;k+2;2;N.to_nat Y;2;N.to_nat X] with ([2;k+2]++[2;N.to_nat Y;2;N.to_nat X]) in Run.
 rewrite ls_app3 in Run. exact Run.
Qed.
End lin3e490_extra.

Module lin3e490_carry.
Import lin3r_rules lin3r_round lin3e35_kap lin3b1_jump lin3c3_marker lin3e83_law lin3e92_inv lin3e92_crossz lin3e9_inv lin3e480_prices lin3e134_tok
 lin3e484_both lin3e9_unit lin3e486_land lin3e20_asc lin3s3_ret lin3e486_front lin3e486_cross lin3e490_extra.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem cross_extra ka i l k r :
 (6<=ka)%nat -> (8<=i)%nat -> (i+2<=2*ka)%nat -> (4096<=k)%nat ->
 let j:=(i+2)%nat in let P:=PK ka in let t:=remT ka j 3 in
 let s:=exS P (Z.to_N t) in let n:=exN P (Z.to_N t) in
 0<=t /\ (s<=2*LpN (S P))%N /\ 3*Z.of_N s+Z.of_N n=KR P-3*t /\
 Z.of_N (bOf (S P) s)=KR P-4*t /\
 after_train_in ka i l k r -[tm]->+
 crossed_at ka j l k (mk6 *> r).
Proof.
 intros K I J B j P t s n.
 assert (H:(6<=ka)%nat) by lia.
 assert (A:(10<=j<=2*ka)%nat) by (unfold j;lia).
 pose proof (proj1 (early_price ka i 2 H ltac:(clear;lia) ltac:(clear - J;lia) ltac:(unfold expZ;(clear - I;lia)))) as C.
 pose proof (capK_big ka ltac:(lia)) as D.
 set (Y:=Z.to_N (tokJ ka i 2)).
 assert (V:4098<=Z.of_N Y /\ Z.of_N Y=tokJ ka i 2) by (unfold Y;lia).
 pose proof (extra_token ka i l k r H I J) as Run.
 set (u:=remT ka j 2). set (z:=Z.to_N u).
 assert (Q:(1<=P)%nat) by (unfold P,PK;lia).
 destruct (rem_amount ka j H ltac:(clear - A j;lia)) as (E & [U _]).
 fold u in E,U. fold P in E.
 assert (Z:Z.of_N z=u) by (unfold z;lia).
 destruct (e9_child P Q z (proj1 (both_landings ka j K A))) as (S1 & _ & T & Hb & Step).
 set (L:=ls l [2;Z.to_nat (amount ka j)]%nat).
 specialize (Step L (Y-2)%N (mk6 *> [S0]^^k *> mk6 *> r) ltac:(clear - C D V Y;lia)).
 replace (N.to_nat z) with (Z.to_nat u) in Step by lia.
 rewrite <- (KR_KU _ Q) in T.
 set (a:=exS P z) in *. set (b:=exN P z) in *.
 set (G:=(Y-2-4)%N) in *.
 pose proof (third_gap ka i H I J) as F. fold j P t u in F.
 destruct (proj2 (rem_amount3 ka j H ltac:(clear - A j;lia))) as (LB & _). fold t in LB. assert (T0:0<=t) by lia.
 assert (E3:(G-bOf (S P) a)%N=Z.to_N t) by (unfold G;(clear - C D F Hb P V Y Z a t u z;lia)).
 pose proof (proj2 (both_landings ka j K A)) as Land. fold P t in Land. rewrite <-E3 in Land.
 destruct (e9_unit P Q a b G (N.of_nat k) L (mk6 *> r) S1 ltac:(unfold G;(clear - C D E3 F G Hb LB P T0 V Y Z a t u z;lia)) Land ltac:(clear - B;lia))
   as (S2 & _ & T2 & Hb2 & Step2).
 rewrite E3 in S2,T2,Hb2,Step2. rewrite Z2N.id in T2,Hb2 by exact T0.
 fold s n in S2,T2,Hb2,Step2. rewrite <-(KR_KU _ Q) in T2.
 split;[exact T0|]. split;[exact S2|]. split;[(clear - C D E3 F G Hb Hb2 P T2 V Y Z a n s t u z;lia)|]. split;[exact Hb2|].
 eapply progress_evstep_trans;[exact Run|].
 eapply evstep_trans;[exact Step|]. rewrite Nat2N.id in Step2.
 unfold crossed_at,kept_at,Arr. fold P t s n.
 change (btoks [Z.to_N (tokJ ka j 2); Z.to_N (amount ka j)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka j 2))]++[2;N.to_nat (Z.to_N (amount ka j))])%nat.
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka j 2))) with
   (6+3*N.to_nat a+N.to_nat b)%nat by (clear - C D E E3 F G Hb Hb2 P T V Y Z a b j s t u z;lia).
 replace (N.to_nat (Z.to_N (amount ka j))) with (Z.to_nat (amount ka j)) by (clear - j;lia).
 exact Step2.
Qed.
End lin3e490_carry.

Module lin3e487_bound.
Import lin3e35_kap lin3e17_law lin3e38_lvk lin3e213_train lin3e361_train lin3e92_inv lin3e480_prices lin3e134_tok lin3e484_both lin3e219_cost
 lin3e484_place lin3e115_entry lin3e485_same lin3e364_value lin3e485_clock lin3e220_merge lin3e363_lower lin3e363_upper lin3e220_choice lin3e222_guard
 lin3e214_end lin3e20_zone lin3e487_gap lin3e38_sz lin3e365_tight lin3e213_pair lin3e104_cst lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma falls_all ka : (6<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 100*p4 (PK ka)<=signedM ka 10 3 (reserve10 ka) /\ 0<childTest ka 10 3 (reserve10 ka).
Proof.
 intros K S1. assert (H:(3<=ka)%nat) by lia. set (q:=PK ka) in *.
 set (g:=gap_at_six ka) in *.
 pose proof (charge_floor ka 10 H) as T. fold q in T.
 pose proof (price_positive ka K) as P.
 pose proof (return_upper q g S1) as U.
 pose proof (lin3e38_lvk.p4_lin q ltac:(destruct S1;lia)) as X. rewrite <-p4_eq in X.
 pose proof (gap_jump ka K) as D. fold g q in D.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia) D) as M.
 rewrite Z.mul_add_distr_l in M.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (1920*p4 q) ltac:(lia)
   (ltac:(lia):10<=remT ka 10 3)) as L0.
 pose proof (Z.mul_nonneg_nonneg (p4 q) (p4 q) ltac:(lia) ltac:(lia)) as N.
 assert (Y:100*p4 q<=signedM ka 10 3 (reserve10 ka)).
 { unfold signedM. rewrite reserve_formula by lia. fold g q. pose proof (proj1 (proj2 S1)). lia. }
 split;[exact Y|]. rewrite child_short in Y by exact H. fold q in Y. destruct S1. lia.
Qed.
Lemma reserve_floor ka : (6<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 p4 (sizeM ka)+4<=Z.of_nat (reserve10 ka).
Proof.
 intros A P. assert (H:(3<=ka)%nat) by lia. set (q:=PK ka) in *. set (g:=gap_at_six ka) in *.
 pose proof (train_ledger q g ltac:(destruct P;lia) (kap_K ka H)) as T.
 cbv zeta in T. pose proof (short_value _ _ P) as (_ & _ & _ & U).
 assert (K:charge_at ka 8<=44*p4 q).
 { pose proof (proj2 (rem_amount ka 8 A ltac:(lia))) as [R _].
   pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as Y0.
   rewrite <-p4_eq,fourS in Y0. unfold charge_at,q. lia. }
 pose proof (A_big _ (proj1 (szPL ka 0 H))) as B. change (1000000<=4^Z.of_nat q) in B.
 rewrite <-p4_eq in B. rewrite fourS in U.
 assert (Y:p4 (sizeM ka)=256*p4 q*p4 q).
 { replace (sizeM ka) with (4+(q+q))%nat by (unfold q,sizeM,PEof;lia).
   rewrite !p4plus. change (p4 4) with 256. ring. }
 
 Local Opaque lin3e83_law.p2 lin3e83_law.uK lin3e83_law.Yq lin3e83_law.cqK lin3e83_law.pK lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.PK Z.pow lin3e92_inv.remT.
 set (x:=p4 q) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) U) as M.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) B) as L.
 rewrite reserve_formula by lia. fold q g. ring_simplify in M. ring_simplify in T. ring_simplify in Y. clear - Y K B M L T. lia.
Qed.
Local Transparent lin3e83_law.p2 lin3e83_law.uK lin3e83_law.Yq lin3e83_law.cqK lin3e83_law.pK lin3b1_jump.LpN lin3e93_sweep.p4 lin3e35_kap.PK Z.pow
 lin3e92_inv.remT.
Lemma test_bound ka : (6<=ka)%nat -> short_space (PK ka) (gap_at_six ka) ->
 4*childTest ka 10 3 (reserve10 ka)<=p4 (sizeM ka).
Proof.
 intros K P. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj2 (early_price ka 10 3 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as R.
 unfold bandR in R. apply Z.leb_le in R.
 pose proof (reserve_floor ka K P) as F.
 pose proof (tight_ceiling (PK ka) (szPL ka 0 H) (remT ka 10 3)
   ltac:(destruct P;lia) ltac:(lia)) as B.
 change (4*billM ka 10 3<5*4^Z.of_nat (sizeM ka)) in B.
 rewrite <-p4_eq in B.
 pose proof (child_short ka 10 3 (reserve10 ka) H) as Y.
 unfold signedM in Y. lia.
Qed.
End lin3e487_bound.

Module lin3e483_back.
Import lin3r_rules lin3r_round lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e196_born lin3c3_marker lin3e205_turn lin3e38_lvk
 lin3e197_span lin3e216_room lin3e213_train lin3e356_width lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap
 lin3e361_train lin3e361_merge lin3e483_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem retreat ka i c y :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 exists j g t, birth_cost (P0K ka) j /\ j<=4 /\
 Z.of_nat g=rebate ka i y j /\ Z.of_nat t=sentE ka (i+2) j /\
 (6000*p4 (P0K ka)<=Z.of_nat g)%Z /\
 short_space (PK ka) g /\
 forall l b r, input ka (i+2) y l (lin3e197_span.behind (baseE ka) b r) -[tm]->+
 near (PK ka) g (ls l [2;t]) b r.
Proof.
 intros K J B Y L. pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (Q:10<=P0K ka) by lia.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 destruct (lin3e205_pair.pair ka (i+2) y K ltac:(lia) A) as (j & X & n & Bj & C & Len & E & Path).
 pose proof (arrival_width _ _ _ _ _ _ Path) as W.
 destruct (rebate_bounds _ _ _ _ _ K J B Y C) as (D & U).
 set (q:=baseE ka). set (G:=gap4 ka (i+2) y j) in *.
 set (I:=(arriveV ka (i+2)-Z.of_nat G)%Z).
 set (g:=Z.to_nat (rebate ka i y j)).
 assert (P: q=S (PK ka)) by (unfold q,baseE,PK;lia).
 assert (H:10<=PK ka) by (unfold PK;lia).
 assert (F:(6000*p4 (P0K ka)<=Z.of_nat g /\ Z.of_nat g=rebate ka i y j)%Z)
   by (unfold g;pose proof (four_pos (P0K ka));lia).
 assert (M:Rep (K1,[0],q,I) X (N.of_nat G)).
 { split;[intro R;subst X;cbn in Len;lia|]. split;[exact Len|].
   split;[reflexivity|]. unfold I,Eh. cbn [hv]. lia. }
 assert (V:(12*Z.of_nat q<=arriveV ka (i+2))%Z).
 { pose proof (high_value ka (i+2) K ltac:(lia)) as T.
   pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as S0.
   rewrite <-p4_eq in S0. unfold q,baseE. lia. }
 assert (T:(I+bk q 0<=0)%Z).
 { unfold rebate in D. fold G q in D. unfold I. pose proof (four_pos (P0K ka)). lia. }
 assert (R:12*q<=G).
 { pose proof (offh3 q 0 ltac:(lia)). pose proof (four_pos (S q)). unfold bk,I in T. lia. }
 destruct (backoff K1 0 q I X (N.of_nat G) ltac:(discriminate) ltac:(lia) M
  ltac:(unfold I;lia) ltac:(lia) ltac:(lia)) as (_ & Step).
 destruct (Step 0inf n 0inf) as (t & _ & Price & _).
 exists j,g,t. split;[exact Bj|]. split;[exact C|]. split;[exact (proj2 F)|].
 split.
 { pose proof (shift_gap ka (i+2) j y K ltac:(lia) C A) as Eq.
   fold G in Eq. unfold sentE,offsetE. fold q. unfold I in Price.
   cbn [kT tlen tc length] in Price. lia. }
 split;[exact (proj1 F)|]. split.
 - split;[exact H|]. split;[pose proof (four_pos (P0K ka));lia|].
   rewrite (proj2 F),<-P. exact U.
 - intros l b r. eapply progress_evstep_trans;[exact (Path _ _)|].
   destruct (Step l n (mk6 *> lin3e197_span.behind q b r)) as (t' & Run & Zt & _).
   replace t' with t in Run by lia. rewrite Nat2N.id in Run.
   assert (Eq:Z.to_nat (- (I + Z.of_nat 0 * p4 (S q) + bk q 0))=g).
   { unfold g,rebate,I. fold G q. f_equal. ring. }
   rewrite Eq in Run.
   replace (q-1) with (PK ka) in Run by lia.
   unfold arrival4,near. fold G q.
   destruct (W0_facts (PK ka) ltac:(lia)) as (_ & _ & _ & E0 & _).
   rewrite E0,<-P. exact Run.
Qed.
End lin3e483_back.

Module lin3e483_join.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e196_born lin3e205_turn lin3e197_span lin3e359_end lin3e360_gap lin3e360_pair lin3e361_train
 lin3e361_merge lin3e361_rear lin3e361_zero lin3e361_end lin3e483_gap lin3e483_back lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid_before ka i y b l r src :=
 let p:=PK ka in
 exists j g t, birth_cost (P0K ka) j /\ j<=4 /\
 Z.of_nat g=rebate ka i y j /\ Z.of_nat t=sentE ka (i+2) j /\
 (6000*p4 (P0K ka)<=Z.of_nat g)%Z /\ short_space p g /\ long_space p b /\
 (Z.of_nat (zerosE p g b)=Z.of_nat b+lin3e213_contact.base (sizeE p)-valueE p g /\
  12*p4 (sizeE p)<=Z.of_nat (remainE p g b))%Z /\
 src -[tm]->+ stackE p g b l [2;t] r.
Theorem before_return ka i c y b v l r src :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z -> Z.of_nat b=leftE ka i c v ->
 src -[tm]->+ input ka (i+2) y l (lin3e197_span.behind (baseE ka) b r) ->
 paid_before ka i y b l r src.
Proof.
 intros K J B Y L V G Run.
 destruct (retreat ka i c y K J B Y L)
   as (j & g & t & Bj & C & E & T & F & Sg & Path).
 pose proof (long_rear ka i c v b K ltac:(lia) V G) as Sb.
 destruct (short_zero _ _ _ Sg Sb) as (Zg & End).
 exists j,g,t. split;[exact Bj|]. split;[exact C|]. split;[exact E|]. split;[exact T|].
 split;[exact F|]. split;[exact Sg|]. split;[exact Sb|]. split;[exact Zg|].
 exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ (Path l b r) (End l [2;t] r))).
Qed.
End lin3e483_join.

Module lin3e490_anchor.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e137_cnt lin3e196_born lin3e354_birth lin3e360_range lin3e359_return lin3e359_end lin3e360_pair
 lin3e361_train lin3e361_merge lin3e361_zero lin3e483_uniform lin3e83_law lin3e484_tag lin3e480_early lin3e484_both lin3e360_open lin3e361_end
 lin3e485_same lin3e213_contact lin3e365_merge lin3e365_start lin3e365_anchor lin3e483_join lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition saved ka v c b :=
 let q:=PK ka in let g:=gap_at_six ka in
 birth_cost (P0K ka) c /\ c<=4 /\ Z.of_nat b=leftE ka 4 c v /\
 short_space q g /\ long_space q b /\
 (Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g /\
  12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z.
Definition at_eight m Fb R b h :=
 let ka:=S m+2 in
 stackE (PK ka) (gap_at_six ka) b (from_index m Fb 8)
    [2;Z.to_nat (amount ka 6)] (suffix12 m R h).
Theorem save_early m Fb R v h :
 let ka:=S m+2 in
 10<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b, saved ka v c b /\ start4_at m Fb R v h -[tm]->+ at_eight m Fb R b h.
Proof.
 intros ka K V. assert (H:3<=ka) by lia.
 assert (J:4+3<=i0K ka) by (unfold i0K;pose proof (Nat.div_mod ka 2 ltac:(lia));
    pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));lia).
 destruct (early_descent ka 4 v H ltac:(lia) (Z.le_trans _ _ _ (funds_next ka H) V))
   as (c & y & b & B & C & (Y & _) & (E & _) & T).
 pose proof (proj1 (early_bounds ka 4 c H ltac:(lia) B)) as L. rewrite <-Y in L.
 assert (A:paid_before ka 4 y b (from_index m Fb 8) (suffix12 m R h) (start4_at m Fb R v h)).
 { eapply (before_return ka 4 c y b v _ _ _ H J B Y L V E).
   unfold start4_at. rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   pose proof (T (from_index m Fb 6) (trainE (next_size (P0K ka)) h R)) as Run.
   rewrite take_pair in Run by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   exact Run. }
 destruct A as (j & g & t & Bj & _ & G & U & _ & F & P & Z & Run).
 assert (Eq:gap_at_six ka=g).
 { pose proof (proj1 (retreat_rem ka 4 _ _ j H J B Y L Bj)) as EqR.
   unfold gap_at_six. change (4+2) with 6 in EqR. rewrite <-EqR,<-G,Nat2Z.id. reflexivity. }
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (I:Z.to_nat (amount ka 6)=t).
 { rewrite (proj1 (pre_amount ka 6 H J)).
   rewrite (birth_round (P0K ka) _ ltac:(lia) Bj) in U.
   change (Z.of_nat t=early_amount ka 6) in U. rewrite <-U,Nat2Z.id. reflexivity. }
 exists c,b. unfold saved,at_eight. cbv zeta. fold ka. rewrite Eq,I.
 exact (conj (conj B (conj C (conj E (conj F (conj P Z))))) Run).
Qed.
Theorem save_both m Fb R v h :
 let ka:=S m+2 in
 6<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b, saved ka v c b /\ start4_at m Fb R v h -[tm]->+ at_eight m Fb R b h.
Proof.
 intros ka K V. destruct (le_dec 10 ka) as [A|A].
 - exact (save_early _ _ _ _ _ A V).
 - destruct (fits_open ka K) as (J & F).
   destruct (proj2 (align_open ka K) ltac:(lia)) as (a & E).
   destruct (anchor_eight m Fb R 9 a v h J F ltac:(lia) E V)
     as (c & b & g & (B & C & G & Y & P & Q & W) & Path).
   fold ka in B,G,Y,P,Q,W.
   rewrite (regular_gap ka a c K E B) in Y.
   assert (D:gap_at_six ka=g) by (unfold gap_at_six;lia).
   assert (U:amount ka 6=tok1 ka (i0K ka+a)).
   { rewrite <-E. apply (aligned_amount ka a 9 ltac:(lia) F ltac:(lia)). }
   exists c,b. unfold saved,at_eight. cbv zeta. fold ka. rewrite D,U.
   exact (conj (conj B (conj C (conj G (conj P (conj Q W))))) Path).
Qed.
End lin3e490_anchor.
