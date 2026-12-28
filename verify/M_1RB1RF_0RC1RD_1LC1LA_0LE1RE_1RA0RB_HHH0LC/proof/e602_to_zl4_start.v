(* 7 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c7_to_e531_head d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e112_to_e216_room e121_to_e202_path
 e12_to_e12_place e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e206_to_e482_bill e206_to_e618_low
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry
 e318_to_i23_rows e33_to_e509_amount e357_path_to_path e35_to_e702_origin e360_to_e496_extra e361_to_h04_return e363_to_e489_up e37_to_e127_toti
 e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e407_to_e490_ten e488_to_e607_rise e494_to_h10_route e497_to_i26_chain e50_to_e87_run e52_to_e52_e2
 e53_to_e231_rear e540_to_e559_prefix e572_to_e595_depth e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary
 e9_to_e16_pi r_to_t_count.
From L3 Require lin3e355_merge.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e602_seed.
Import lin3e221_loop lin3e227_start lin3e476_step lin3e506_start lin3e540_entry lin3e550_first lin3e558_chain lin3e559_bill lin3e560_gap lin3e572_real
 lin3e583_depth lin3e595_depth lin3e595_return lin3e602_drive lin3e91_chain.
Section Far. Context {ic:lin3e476_step.Far}.
Definition measuredSeed n bare u f j c :=
 let k:=level n in lin3e506_start.reserve k j /\
 measured n (Fb1R (S n)) bare u f 0 true (firstHeight k) (zStart k j) c.
Theorem seed_origin n bare u f j c :
 let k:=level n in let i:=reserve_at bare u in
 6<=k -> jump_at k+3<=i -> measuredSeed n bare u f j c ->
 openingFour k j /\ strongPrice (jump_at k) (firstToken k j) /\
 exists x,firstPrice k x /\ routeFrom (secondData k x) i (firstSeed k j).
Proof.
 intros k i K B (Seed & M).
 pose proof (regular_priced n _ bare u f j c (lin3r_rules.le_4_6 _ K) B Seed M) as Y.
 pose proof (regular_opening n j (lin3r_rules.le_4_6 _ K) Seed) as O.
 split;[exact O|]. split;[exact Y|].
 destruct (first_price k ltac:(lia)) as (x & X & _).
 exists x. exact (conj X (regular_origin n bare u f c j x K X O Y M)).
Qed.
End Far.
End lin3e602_seed.

Module lin3e607_class.
(* lin3e607_class: classes mod 4 of the amounts at the opening of a level: what the steps in lin3e607_stack, _joinv, _train need. *)
(* THE OPENING, part 1: the amount v at the fourth chunk, with its class mod 4, every level m>=1 (ka=m+3) *)
Section C4_o1.
Import lin3e357_path lin3e204_marker lin3e205_arrival lin3e205_pair lin3e208_gaps lin3e12_place lin3e204_end lin3e359_cross lin3e359_walk lin3e359_return
 lin3e105_skel List Arith NArith ZArith Lia lin3e36_resK lin3e203_ret lin3e9_inv lin3e20_zone lin3e361_train lin3e361_end lin3e361_zero lin3e359_end
 lin3e365_budget lin3e220_merge lin3e222_child lin3e222_values lin3e213_pair Individual62 ES_v3 lin3e359_size lin3e209_supply lin3e407_stack lin3e213_train
 lin3e365_start lin3t_round lin3e82_word lin3e196_born lin3e356_width lin3e357_left lin3e354_birth lin3e9_unit lin3r_rules lin3r_round lin3d27_death
 lin3d31_child lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e136_gap lin3c3_marker lin3e51_wake lin3d25_train lin3e93_sweep lin3e197_bounds
 lin3e197_dash lin3e197_span lin3e17_val lin3k_phi lin3e107_cfold.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition widths ka := (Z.of_nat (pair_width ka 0+pair_width ka 2))%Z.
Definition stack_class m Fb R d lim src :=
 let ka:=S m+2 in let q:=next_size (P0K ka) in
 exists v h,(p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ tagged lim (d-power q) h)%Z /\
 (Z.of_nat v mod 4=widths ka mod 4)%Z /\ src -[tm]->+ start4_at m Fb R v h.
Lemma Lp_odd k : 1<=k -> exists a,Lp k=4*a+1.
Proof. intro H. destruct k;[lia|]. rewrite lin3r5_chain.Lp_S. exists (Lp k). lia. Qed.
Lemma mass_four p : exists a,(Z.of_nat (tlenN (dtsN p))=4*a)%Z.
Proof. pose proof (mass_formula p) as H. unfold trainMass in H. exists (Z.of_nat (tlenN (dtsN p))/4)%Z. lia. Qed.
Theorem stack_four m Fb R d lim src : 1<=m -> 4<=i0K (S m+2) ->
 (power (next_size (P0K (S m+2)))<=d)%Z ->
 regular_four_at_tag m Fb R d lim src -> stack_class m Fb R d lim src.
Proof.
 intros M I4 Pow (c & x & y & u & g & Birth & C & D & Y & U & Mod & ((Far & Max) & Tag) &
   b & X & n & _ & B & L & E & _ & Width & Path).
 unfold stack_class. cbv zeta.
 set (ka:=S m+2) in *. set (p:=P0K ka) in *.
 assert (H:3<=ka) by (unfold ka;lia).
 assert (P:10<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 destruct (regular_marker ka 0 c x y u b X n H ltac:(lia) C D Y U B L E) as (A & Run).
 pose proof (proj2 (regular_supply ka 0 c x y H ltac:(lia) C D Y)) as Sup.
 pose proof (initial_budget p u (pair_width ka 2) _ P (proj2 U) (early_width ka 2 H ltac:(lia)) Sup) as T.
 set (J:=inputV ka 0 x y u b) in *.
 pose proof (returned_bound p _ P A) as F.
 set (l:=residual m false (Lres m Fb)) in *.
 destruct (Run l (trainR (dtr (wide p-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> R)))
  as (W & G & j & RepW & Cost & Turn).
 destruct (regular_return p J W G g P A RepW (Z.le_trans _ _ _ Pow Far)) as (Paid & Next).
 destruct (Next l j R) as (v & Price & Lo & Back).
 assert (V:(Z.of_nat v=Z.of_nat (u+pair_width ka 2+first_cost p (beyondDb ka 0 x y)+fee p)
    +returnV p J+p4 (S (next_size p))-4*Z.of_nat (next_size p)-6)%Z).
 { fold p in Cost. clear - Width Price Cost. lia. }
 exists v,(remR (next_size p) (returnV p J) g). split;[split;[split;[exact Lo|clear - V T F;lia]|]|split].
 - apply debit_tag;[exact (conj (conj Far Max) Tag)|exact Paid|exact Pow|apply return_mod].
 - pose proof D as D0. pose proof Y as Y0. pose proof (birth_round p c ltac:(lia) Birth) as Eq. rewrite Eq in D,Y.
   pose proof (first_span ka 0 H ltac:(lia)) as Sp. cbv zeta in Sp. fold p in Sp.
   pose proof (span_add _ _ _ D) as Sa. pose proof (shed_four p) as Sh.
   assert (Bd:(Z.of_nat (beyondDb ka 0 x y) mod 4=(Z.of_nat y-2) mod 4)%Z).
   { assert (B0:0<beyondDb ka 0 x y) by (pose proof (proj1 (regular_supply ka 0 c x y H ltac:(lia) C D0 Y0)) as Low;unfold payDb in Low;clear - Low;lia).
     unfold beyondDb,endI,postI,gdead in B0 |- *. rewrite fourS in B0 |- *.
     assert (Y2:2<=y).
     { pose proof (lin3e359_size.regular_exit p _ P (enabled ka 0 (cQ (S p)) H ltac:(lia) ltac:(rewrite <-Eq;exact C))) as Q. rewrite <-Y in Q.
       pose proof (lin3e216_room.compare_p4 1 (S (wide p)) ltac:(lia)) as Q2. change (p4 1) with 4%Z in Q2. clear - Q Q2. lia. }
     clear - B0 Y2. lia. }
   destruct (Lp_odd (wide p-1) ltac:(unfold wide;lia)) as [a1 L1].
   destruct (mass_four (S (S p))) as [a2 L2]. destruct (mass_four (2*p)) as [a3 L3].
   unfold first_cost,fee in V. unfold top_exit,afterE in Y. unfold returnV,afterDd in V. rewrite p4S' in Y,V.
   unfold widths. rewrite L1 in V. clear - V L2 L3 Bd Mod Sp Sa Sh Y. lia.
 - eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Turn|exact Back].
Qed.
End C4_o1.
(* classes mod 4 of the numbers of the opening, every ka>=4 *)
Section C4_c2.
Import Arith List Lia NArith ZArith Bool Individual62 ES_v3 lin3e9_unit lin3e9_inv lin3e17_law lin3e27_geo lin3e35_kap lin3e36_res lin3e39_inst lin3e39_sz
 lin3e42_fast lin3e78_old lin3e83_law lin3e92_inv lin3e134_tok lin3e134_pat lin3e213_train lin3e213_contact lin3e222_values lin3e222_child lin3e222_guard
 lin3e485_clock lin3e485_same lin3e492_rem lin3e196_balance lin3e205_arrival lin3e360_pair lin3e361_zero lin3e361_end lin3e361_train lin3e364_offset
 lin3e226_descent lin3e196_born lin3e490_anchor lin3e480_early lin3e190_merge lin3e20_zone lin3e27_merge lin3e220_merge lin3e16_child lin3e89_tokj
 lin3e208_marker lin3e362_count lin3r20_round lin3b1_jump lin3t_round lin3e107_cfold lin3e484_both lin3e36_ar lin3e364_value lin3e38_sz lin3e93_sweep
 lin3e82_word.
Local Open Scope Z_scope.
Lemma width_four ka : (3<=ka)%nat -> Z.of_nat (PK ka) mod 4=0.
Proof. intro K. destruct (lK_odd ka K) as [t T]. unfold PK,P0K. lia. Qed.
Lemma two_pow_four e : 2<=e -> exists a,2^e=4*a.
Proof. intro H. exists (2^(e-2)). replace e with (2+(e-2)) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity. Qed.
Lemma strength_four ka i : exists a,strength ka i=4*a.
Proof.
 unfold strength,sO.
 replace (Z.of_N (40*lK ka+84+lin3e36_res.cK ka*Ai i)) with (2*(20*Z.of_N (lK ka)+42+(174+60*Z.of_N (lin3e36_res.uK ka))*Z.of_N (Ai i)))
  by (unfold lin3e36_res.cK;lia).
 exists (lin3e36_ar.cz (Z.of_N (lK ka))*Z.of_N (WK ka)*Z.of_N (16^N.of_nat i)-Z.of_N (WK ka)+(20*Z.of_N (lK ka)+42+(174+60*Z.of_N (lin3e36_res.uK ka))*Z.of_N (Ai i))-2). ring.
Qed.
Theorem left_four ka i c v : (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 leftE ka i c v mod 4=(Z.of_nat v+2) mod 4.
Proof.
 intros K I B. unfold leftE. rewrite (offset_exact ka i c K I B). cbv zeta.
 destruct (strength_four ka i) as [a ->]. unfold exitCost,arriveV. rewrite !lin3e213_train.fourS. lia.
Qed.
Theorem saved_gap ka v c b : (4<=ka)%nat -> saved ka v c b ->
 let t:=remainE (PK ka) (gap_at_six ka) b in (0<afterChild ka t)%nat ->
 Z.of_nat (afterChild ka t) mod 4=(Z.of_nat v+2) mod 4.
Proof.
 intros K (B & _ & E & _ & _ & Z0 & Low) t P. assert (K3:(3<=ka)%nat) by lia.
 pose proof (left_four ka 4 c v K3 ltac:(pose proof (proj1 (fits_open ka K));lia) B) as L. rewrite <-E in L.
 pose proof (width_four ka K3) as W. pose proof (lin3e9_inv.mZ_pos 0) as Dummy. clear Dummy.
 pose proof (lin3e213_train.four_pos (sizeE (PK ka))) as Pos.
 unfold t,afterChild,remainE in P,Low |- *. pose proof (lin3e38_sz.regP ka K3) as R. pose proof (chP ka K3) as Ch. rewrite (ccU_R _ R Ch) in P |- *.
 unfold lin3e213_contact.base,lin3e213_contact.evenF in Z0.
 assert (Sz:sizeE (PK ka)=(2*S (PK ka)+2)%nat) by (unfold sizeE,tailSize;lia).
 rewrite Sz in Z0,P,Low,Pos |- *. rewrite (psiE0_R _ R Ch) in Z0. rewrite (cOv_R _ R Ch) in P,Low |- *.
 unfold valueE,bias,normal in Z0. cbn [baseF tlen tc length] in Z0.
 fold t. clear - Z0 L W P Low Pos. lia.
Qed.
Theorem count_four ka : (4<=ka)%nat -> start_count ka mod 4=0.
Proof.
 intro K. assert (K3:(3<=ka)%nat) by lia. pose proof (width_four ka K3) as W.
 assert (Q:(1<=PK ka)%nat) by (unfold PK;lia).
 pose proof (train_ledger (PK ka) (gap_at_six ka) Q (kap_K ka K3)) as T. cbv zeta in T.
 pose proof (rem_four ka 6 2 K3 (le_n _) ltac:(vm_compute;discriminate)) as R.
 assert (G:Z.of_nat (gap_at_six ka)=remT ka 6 2).
 { unfold gap_at_six. pose proof (proj2 (rem_amount ka 6 K ltac:(lia))) as (L & _). lia. }
 rewrite G in T. unfold start_count.
 replace (p4 (PK ka)) with (4*p4 (PK ka-1)) in T by (rewrite <-lin3e213_train.fourS;f_equal;lia).
 clear - T R W. revert T. generalize (independent (PK ka) (gap_at_six ka)). generalize (shift0 (headI (PK ka) (gap_at_six ka))).
 generalize (p4 (PK ka-1)). intros p h I T.
 replace (4*p*(160-1920*(h+2)+4096*(4*p)+7680*(4*p))) with (4*(p*(160-1920*(h+2)+4096*(4*p)+7680*(4*p)))) in T by ring.
 revert T. generalize (p*(160-1920*(h+2)+4096*(4*p)+7680*(4*p))). intros. lia.
Qed.
Theorem reserve_four ka : (4<=ka)%nat -> (4100<=reserve10 ka)%nat -> Z.of_nat (reserve10 ka) mod 4=3.
Proof.
 intros K B. assert (K3:(3<=ka)%nat) by lia. pose proof (width_four ka K3) as W.
 pose proof (count_four ka K) as C.
 unfold reserve10,lin3e485_clock.charge_at in B |- *.
 rewrite (KR_R _ (lin3e38_sz.regP ka K3)) in B |- *.
 lia.
Qed.
Theorem ten_mass ka s n : (4<=ka)%nat -> (4100<=reserve10 ka)%nat -> childNumbers ka 10 3 (reserve10 ka) s n ->
 (Z.of_N n+Z.of_nat (cellsFN (FO (above ka) tE) s)) mod 4=0.
Proof.
 intros K B (_ & _ & M). assert (K3:(3<=ka)%nat) by lia. pose proof (width_four ka K3) as W.
 pose proof (reserve_four ka K B) as Rv. pose proof (rem_four ka 10 3 K3 ltac:(lia) ltac:(vm_compute;discriminate)) as R.
 unfold childMass3 in M. pose proof (OGPE_R _ (lin3e38_sz.regP ka K3)) as O.
 assert (D:gainM ka 10 3-psiIn ka 10 3=remT ka 10 3+8*Z.of_N (LpN (PK ka))+11*Z.of_nat (PK ka)+42).
 { change (gainM ka 10 3-psiIn ka 10 3) with ((128*4^Z.of_nat (PK ka)+1)*remT ka 10 3+OGc (S (PK ka)) (KR (PK ka)) true-(128*4^Z.of_nat (PK ka)*remT ka 10 3+PEc (S (PK ka)) (KR (PK ka)) true)).
   revert O. generalize (OGc (S (PK ka)) (KR (PK ka)) true) (PEc (S (PK ka)) (KR (PK ka)) true). intros. lia. }
 assert (F:exists a,FF (childWidth ka)=4*a).
 { unfold FF. exists (4^(Z.of_nat (childWidth ka)+1)). replace (Z.of_nat (childWidth ka+2)) with (Z.succ (Z.of_nat (childWidth ka)+1)) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
 destruct F as [a F]. rewrite F in M. unfold childWidth in M. clear - M D W Rv R. lia.
Qed.
End C4_c2.
(* classes mod 4 from the saved gap y0 to the start number j, every ka>=3 *)
Section C4_c3.
Import lin3e355_merge Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e94_reg lin3e9_inv Znumtheory Zpow_facts lin3e27_geo lin3e216_room lin3e16_turn
 lin3m2_ahalf lin3e27_merge lin3e213_pair lin3e220_choice lin3e220_merge lin3e220_branches lin3e212_merge lin3e35_cst lin3e9_unit lin3e20_zone lin3e27_law
 lin3e35_kap lin3e237_value lin3e237_budget lin3e38_l1c lin3e222_guard lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_sz lin3e196_born
 lin3e218_limit lin3e354_birth lin3e38_lvl lin3e92_inv lin3e39_inst lin3e39_sz lin3e38_k2 lin3e83_law lin3e134_tok lin3e134_pat lin3e224_class lin3e223_token
 lin3e223_cycle lin3e222_values lin3e222_child lin3e213_train lin3e93_sweep lin3e16_child.
Local Open Scope Z_scope.
Lemma ladder_four ka : (3<=ka)%nat -> c2K ka mod 4=3.
Proof.
 intro K. destruct (lK_odd ka K) as [t T]. unfold c2K,c2z.
 assert (M:mZ (ka+5)=4*4^Z.of_nat (ka+5)) by (unfold mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 replace (4^Z.of_nat ka) with (4*4^Z.of_nat (ka-1)) by (rewrite <-Z.pow_succ_r by lia;f_equal;lia).
 set (x:= -(397*(4*4^Z.of_nat (ka-1))+Z.of_N (lK ka)+8)).
 pose proof (Z.div_mod x (mZ (ka+5)) ltac:(pose proof (mZ_pos (ka+5));lia)) as D. rewrite M in D at 1.
 replace (4*4^Z.of_nat (ka+5)*(x/mZ (ka+5))) with (4*(4^Z.of_nat (ka+5)*(x/mZ (ka+5)))) in D by ring.
 unfold x at 1 in D. lia.
Qed.
(* the high value: the small date 12 holds only few digits of the ladder for a large ka, but always the last one *)
Theorem high_four ka i t : (3<=ka)%nat -> 2<=expZ i (2+t) -> balanced ka (remT ka i (2+t)) mod 4=3.
Proof.
 intros K E. pose proof (factor_balance ka (remT ka i (2+t))) as B.
 rewrite (vv_tok ka K) in B by (unfold expOK;unfold expZ in E;lia).
 rewrite Yq_cs in B. destruct (two_pow_four _ E) as [a A]. rewrite A in B.
 pose proof (hres2_K ka K) as R. pose proof (ladder_four ka K) as L.
 pose proof (Z.div_mod (kap2K ka+(lam2-1)*c2K ka) (mZ (ka+5)) ltac:(pose proof (mZ_pos (ka+5));lia)) as D. rewrite R in D.
 assert (M:mZ (ka+5)=4*4^Z.of_nat (ka+5)) by (unfold mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity). rewrite M in D.
 assert (F:exists u,lam2=4*u) by (exists (lam2/4);vm_compute;reflexivity). destruct F as [u U].
 unfold vL in B. set (b:=balanced ka (remT ka i (2+t))) in *.
 set (z1:=4^Z.of_nat (ka+5)*((kap2K ka+(lam2-1)*c2K ka)/(4*4^Z.of_nat (ka+5)))) in *.
 assert (D1:kap2K ka+(lam2-1)*c2K ka=4*z1) by (unfold z1;clear - D;lia).
 set (z2:=magnify ka*(17*(1479*(cqK ka*1021^Z.of_nat (2+t-2)*a))*(5*Bq ka-1))) in *.
 assert (B1:kap2K ka+(lam2-1)*b=4*z2) by (unfold z2;rewrite (Z.add_comm (kap2K ka));rewrite B;ring).
 clearbody z1 z2 b. rewrite U in D1,B1. assert (X:b-c2K ka=4*(u*(b-c2K ka)+z1-z2)) by (clear - D1 B1;lia).
 revert X. generalize (u*(b-c2K ka)). intros w X. clear - L X. lia.
Qed.
Theorem lower_four ka i t y : (3<=ka)%nat -> (0<lowerGap ka i t (N.of_nat y))%nat ->
 Z.of_nat (lowerGap ka i t (N.of_nat y)) mod 4=(Z.of_nat y+2) mod 4.
Proof. intros K P. pose proof (width_four ka K). unfold lowerGap in *. lia. Qed.
Theorem cycle_four ka i t w : (3<=ka)%nat -> (0<cycleRear ka i t w)%nat ->
 Z.of_nat (cycleRear ka i t w) mod 4=Z.of_nat w mod 4.
Proof.
 intros K P. pose proof (bill_zero ka (i+2) (S (2+t)) K).
 assert (E:lin3m2_ahalf.cOv (sizeM ka)=4%nat).
 { unfold sizeM,PEof. replace (2*PK ka+4)%nat with (2*S (PK ka)+2)%nat by lia.
   exact (cOv_R _ (lin3e38_sz.regP ka K) (chP ka K)). }
 unfold cycleRear,residueM,remain,signedM in *. lia.
Qed.
Lemma carry_four_l4 ka i j w s n : (3<=ka)%nat -> childNumbers ka i j w s n -> Z.of_N (bOf (above ka) s) mod 4=0.
Proof.
 intros K (U & T & _). pose proof (width_four ka K) as W0. rewrite (bOf_psi _ _ U).
 pose proof (psiO0_K ka K) as A. pose proof (uEcQ_K ka K) as B.
 unfold above,childWidth in *. unfold childPsi15,CD in T. fold (pc3 (PK ka)) in T. rewrite !third_ff in T.
 assert (F:exists a,FF (lin3e222_guard.childWidth ka)=4*a).
 { unfold FF,lin3e222_guard.childWidth. exists (4^(Z.of_nat (2*PK ka+3)+1)). replace (Z.of_nat (2*PK ka+3+2)) with (Z.succ (Z.of_nat (2*PK ka+3)+1)) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
 destruct F as [a F]. rewrite F in T. rewrite Z.pow_2_r in T.
 replace (30*(4*a)*(psiIn ka i j-(Z.of_nat w-4))) with (4*(30*a*(psiIn ka i j-(Z.of_nat w-4)))) in T by ring.
 revert T A B W0. generalize (30*a*(psiIn ka i j-(Z.of_nat w-4))) (4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka)). unfold pc3. intros. lia.
Qed.
End C4_c3.
End lin3e607_class.

Module lin3e607_stack.
(* lin3e607_stack: the opening from the amount v to the saved gap, each with its class mod 4. *)
Import List lin3e203_ret lin3e359_end lin3e360_open lin3e361_end lin3e361_train lin3e361_zero lin3e365_bound lin3e365_merge lin3e480_early lin3e485_clock
 lin3e485_same lin3e494_front lin3e487_bound lin3e489_up lin3e490_anchor lin3e490_max lin3e490_ten lin3e134_tok lin3e209_supply lin3e216_room lin3e366_drop
 lin3e366_join lin3e370_limit lin3e480_prices lin3e490_post lin3e491_mass lin3e407_stack lin3e407_ledger lin3e366_train lin3e16_child lin3e35_kap lin3e36_res
 lin3e78_old lin3e16_turn lin3e213_train lin3r13_psi lin3e9_inv lin3e20_zone lin3e222_guard lin3e222_child lin3e222_values lin3e213_pair lin3e233_word
 lin3e246_phase lin3e365_middle lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3e190_merge lin3e93_sweep lin3e107_cfold lin3e607_class.
Lemma even_cells q s : Z.of_nat (cellsFN (FO q t1) s)=(Z.of_nat (cellsFN (FO q tE) s)+1)%Z.
Proof. rewrite lin3e239_cells.odd_cells. pose proof (psiO_cells q s) as E. unfold lin3r13_psi.psi in E. lia. Qed.
Theorem exact_next ka i j w s n g l Xs r : 3<=ka ->
 childNumbers ka i j w s n ->
 (0<childTest ka i j w /\ 4*childTest ka i j w<=p4 (sizeM ka))%Z ->
 let G:=N.of_nat (afterChild ka g) in
 (Z.of_N G<=p4 (sizeM ka)*p4 (sizeM ka))%Z ->
 stoppedOdd (above ka) r (ascent ka l Xs s n g r) (ls l (btoks Xs)) s n G.
Proof.
 intros H T (A & B) G D.
 pose proof (child_middle ka i j w s n G H T A B D) as M.
 split;[exact M|].
 pose proof (odd_register (above ka) s G (ls l (btoks Xs)) (N.to_nat n) r
   ltac:(unfold above,childWidth;lia) (proj1 T) M) as At.
 unfold G in *. rewrite Nat2N.id in At |- *. exact At.
Qed.
Definition tag_odd m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 let l:=from_index m Fb 12 in let g:=gap_at_six ka in let w:=reserve10 ka in
 exists v h c b, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ tagged lim (d-power q) h)%Z /\
 (Z.of_nat v mod 4=widths ka mod 4)%Z /\ 4100<=w /\
 saved ka v c b /\
 let t:=remainE (PK ka) g b in let r:=suffix12 m R h in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t)<=Z.of_nat v)%Z /\
 exists s n, childNumbers ka 10 3 w s n /\
 let dst:=ascent ka l (stripe ka 10 1) s n t r in
 src -[tm]->+ dst /\
 stoppedOdd (above ka) r dst (ls l (btoks (stripe ka 10 1))) s n (N.of_nat (afterChild ka t)).
Theorem preserve_odd m Fb R d lim src : 4<=S m+2 ->
 stack_class m Fb R d lim src -> tag_odd m Fb R d lim src.
Proof.
 intros K Start. set (ka:=S m+2) in *. assert (H:3<=ka) by lia.
 pose proof (proj1 (fits_open ka K)) as J.
 destruct Start as (v & h & ((Lo & Hi) & Far) & Cls & Run).
 destruct (save_both m Fb R v h K Lo) as (c & b & X & Next).
 destruct (saved_merge m Fb R v h c b K X) as (W & rho & n & Paid & Step).
 fold ka in Lo,Hi,Far,X,W,Paid,Step.
 pose proof X as (_ & _ & _ & F & _ & _ & L).
 set (t:=remainE (PK ka) (gap_at_six ka) b) in *.
 assert (Y0:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia). rewrite Y0 in L.
 destruct (climb_fixed ka (from_index m Fb 12) (stripe ka 10 1) t (suffix12 m R h) rho n K W Paid F L)
  as (G & s & z & Num & Up).
 pose proof (test_bound _ K F) as Limit.
 pose proof (proj2 (falls_all _ K F)) as Y.
 pose proof (saved_ceiling ka v c b H J X) as Room. fold t in Room.
 pose proof (available ka v H Hi) as U.
 exists v,h,c,b. split;[exact (conj (conj Lo Hi) Far)|]. split;[exact Cls|]. split;[exact W|]. split;[exact X|].
 split;[exact (conj G Room)|]. exists s,z. split;[exact Num|]. split.
 - eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Next|].
   eapply progress_trans;[exact Step|exact Up].
 - apply (exact_next _ _ _ _ _ _ _ _ _ _ H Num (conj Y Limit)).
   rewrite nat_N_Z. exact (Z.le_trans _ _ _ Room U).
Qed.
Definition tag_saved m Fb R d lim src :=
 let ka:=S m+2 in let z:=depthD ka in
 exists y f, (p4 (S z)<=Z.of_nat y<=120*p4 z /\ tagged lim (d-power (next_size (P0K ka))-power z) f)%Z /\
 (Z.of_nat y mod 4=(widths ka+2) mod 4)%Z /\ src -[tm]->+ post_saved m Fb R y f.
Theorem preserve_saved m Fb R d lim src :
 let ka:=S m+2 in
 4<=ka ->
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z ->
 tag_odd m Fb R d lim src -> tag_saved m Fb R d lim src.
Proof.
 intros ka K6 Budget (v & h & c & b & ((_ & Hi) & (Far & BoundH) & Tag) & Cls & Rsv & X & (Low0 & Cap) & s & n & T & Run & M & W & N & j & Q & Cost & At).
 assert (K:3<=ka) by (unfold ka;lia).
 fold ka in Hi,Far,BoundH,X,T,Cls,Rsv.
 pose proof (ten_mass ka s n K6 Rsv T) as Ten.
 pose proof X as (_ & _ & _ & Space & _).
 pose proof (falls_all ka K6 Space) as (Pos & _).
 pose proof (four_pos (PK ka)).
 pose proof (proj2 (linear_price ka 10 3 K6 ltac:(clear;lia) ltac:(clear;lia) ltac:(unfold expZ;clear;lia))) as A.
 fold ka in Cap.
 pose proof (compare_p4 (S (S (next_size (P0K ka)))) (above ka)
   ltac:(unfold above,childWidth,PK,next_size,end_size,tsize;lia)) as Scale.
 rewrite fourS in Scale. pose proof (four_pos (S (next_size (P0K ka)))).
 pose proof (ascent_band ka 10 (reserve10 ka) s n (N.of_nat (afterChild ka (remainE (PK ka) (gap_at_six ka) b)))
   K A ltac:(clear - Pos H;lia) T ltac:(clear - Scale Hi Cap H0;lia)) as Bound.
 rewrite At,(shapeD m R h) in Run.
 destruct (train_return (above ka) (spanD ka) _ W N h (scalesD ka) M Q
   ltac:(clear - Budget Far;unfold depthD in Budget;lia)) as (((L & U) & E) & Step).
 destruct (Step (ls (from_index m Fb 12) (btoks (stripe ka 10 1))) j R)
   as (y & (Y & Exact) & Move).
 pose proof (return_limit _ _ _ _ (scalesD ka) M Bound) as Max.
 cbn [clS firstOdd] in Cost. rewrite Cost in Exact.
 match type of E with Z.of_nat ?f = _ => exists y,f end. split.
 - split;[split;[exact Y|clear - Max Exact;unfold depthD;unfold ka in *;rewrite Exact;exact Max]|]. unfold depthD. fold ka. match type of E with _=(_-lin3e366_drop.billD ?z0 (valueD ?p0 ?I0))%Z =>
   pose proof (bill_mod z0 p0 I0) as Zero end.
   unfold tagged. clear - E Far U BoundH L Tag Zero. unfold ka in *. lia.
 - split;[|exact (progress_evstep_trans _ _ _ _ Run Move)].
   assert (Gp:0<afterChild ka (remainE (PK ka) (gap_at_six ka) b)) by (pose proof (four_pos (sizeM ka)) as Z4;fold ka in Low0;clear - Low0 Z4;lia).
   pose proof (saved_gap ka v c b K6 X Gp) as Gm. cbv zeta in Gm.
   pose proof (even_cells (above ka) s) as Ce.
   fold ka in Exact,Cls,Gm,Ten |- *.
   revert Exact Gm Ten Cls Ce. rewrite !Nat2N.id. unfold mass,returnD,valueD. rewrite !lin3e213_train.fourS.
   destruct (mass_four (S (S (spanD ka)))) as [tm Tm]. unfold trainMass.
   clear - Tm. lia.
Qed.
End lin3e607_stack.

Module lin3e607_joinv.
Import lin3r_rules lin3e491_fund lin3c3_marker lin3e137_cnt lin3e203_ret lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e223_token lin3e359_end
 lin3e35_kap lin3e360_open lin3e366_join lin3e367_join lin3e370_initial lin3e486_front lin3e490_post lin3e223_cycle lin3e494_front lin3e223_return
 lin3e224_rear lin3e224_class lin3e92_inv lin3e224_cross lin3e224_merge lin3e498_band lin3e607_stack lin3e93_sweep lin3e607_class lin3e494_place.
Definition within (lim:Z*Z) f :=
 (Z.of_nat f<=fst lim /\ Z.of_nat f mod 4=snd lim)%Z.
Definition tag_join n Fb R d lim src :=
 let ka:=level n in let z:=depthD ka in
 exists f W s x u v, within lim f /\ let g:=cycleRear ka 12 1 W in
 let y:=upperRemainder ka s g in
 let r:=mk6 *> end_train z f R in
 (Z.of_nat W mod 4=widths ka mod 4)%Z /\ 
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 z)%Z /\
 highBand ka (balanced ka (remT ka 12 3)) /\
 exists rho b, highPaid ka (balanced ka (remT ka 12 3)) rho b /\
 src -[tm]->+ highState ka (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) y r rho b.
Theorem preserve_join n Fb R d lim src :
 4<=level n -> tag_saved (S n) Fb R d lim src -> tag_join n Fb R d lim src.
Proof.
 intros K (y0 & f & (B0 & (Far & Max) & Tag) & Cls & Start).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 fold ka in B0,Far. fold z in B0,Far.
 pose proof (paid_range ka y0 _ K (proj1 (wideD ka)) B0) as Y.
 pose proof (return_room ka y0 (proj1 B0)) as U.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as O.
 change (4096<=p4 (upperP ka))%Z in O.
 set (W:=lowerGap ka 12 1 (N.of_nat y0)).
 assert (Run:src -[tm]->+ placed ka 12 2 (from_index (S n) Fb 14) W (mk6 *> end_train z f R)).
 { set (l:=from_index (S n) Fb 14).
   set (r:=end_train z f R).
   assert (J:from_index (S n) Fb 12=two_in ka 10 l).
   { unfold l,from_index. replace (cntA (S n) false-12) with (S (S (cntA (S n) false-14)))
      by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia). reflexivity. }
   unfold post_saved in Start. rewrite J,lin3d27_death.CHr_ls in Start.
   pose proof (stripe_run ka 10 1 l (N.of_nat y0-2)%N (mk6 *> r)
     [2;y0] [lin3r_round.Tp] r [] K ltac:(lia) ltac:(repeat constructor;lia) eq_refl
     ltac:(replace (N.to_nat (N.of_nat y0-2)) with (y0-2) by lia;apply lin3e205_turn.peel;lia)
     (Forall_nil _)) as Step.
   rewrite app_nil_r in Step.
   destruct (place_after ka 10 1 (N.of_nat y0) l (mk6 *> r) K ltac:(lia)
     ltac:(lia) U) as (_ & _ & _ & Place).
   eapply progress_trans;[exact Start|]. eapply progress_trans;[exact Step|exact Place]. }
 clear Start U O. unfold W in Y. fold W in Y. fold z in Y. rename Y into Amount. pose proof (proj1 Amount) as L.
 assert (Wc:(Z.of_nat W mod 4=widths ka mod 4)%Z).
 { assert (Wp:0<W) by (pose proof (lin3e213_train.four_pos z) as Z4;clear - L Z4;lia).
   unfold W in Wp |- *. rewrite (lower_four ka 12 1 y0 ltac:(clear - K;lia) Wp). change (S (S n)+2) with ka in Cls. clear - Cls. lia. }
 set (r:=mk6 *> end_train z f R) in *.
 set (l:=from_index (S n) Fb 28).
 assert (J:from_index (S n) Fb 14=lin3i26_chain.relayStack ka 12 l).
 { unfold ka,level,l,from_index.
   replace (cntA (S n) false-14) with (14+(cntA (S n) false-28))
     by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
   reflexivity. }
 rewrite J in Run.
 destruct (lin3i26_chain.open_chain ka 0 W l r z ltac:(lia) K (proj1 (wideD ka)) Amount)
   as (s & x & u & v & rho & b & C & V & Y & B & Paid & Move).
 exists f,W,s,x,u,v. split;[exact (conj Max Tag)|]. split;[exact Wc|]. split;[exact (conj Far Amount)|].
 split;[exact C|]. split;[exact V|]. split;[exact Y|]. split;[exact B|].
 exists rho,b. split;[exact Paid|]. exact (progress_trans _ _ _ _ Run Move).
Qed.
End lin3e607_joinv.

Module lin3e607_train.
(* the start number j from the saved gap W *)
Import lin3e602_drive lin3r_rules lin3e499_train lin3c3_marker lin3e203_ret lin3e216_room lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_return
 lin3e224_class lin3e224_cross lin3e224_rear lin3e225_contact lin3e225_short lin3e227_above lin3e359_end lin3e359_return lin3e35_kap lin3e360_open
 lin3e366_join lin3e371_drain lin3e371_end lin3e371_tower lin3e494_front lin3e498_band lin3e499_contact lin3e92_inv lin3e398_chain lin3e240_guard
 lin3e607_joinv lin3e93_sweep.
Section Token.
Import lin3e20_zone lin3e355_upper lin3e213_train lin3e17_law lin3e38_sz lin3e38_cyc lin3e39_sz lin3e39_inst lin3e214_end lin3e222_child lin3e17_val
 lin3e107_cfold lin3e38_fin lin3e607_class.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem token_four ka z W s x j : 3<=ka -> carryData ka 12 1 s x -> highBand ka (balanced ka (remT ka 12 3)) ->
 0<upperRemainder ka s (cycleRear ka 12 1 W) ->
 (Z.of_nat W mod 4=widths ka mod 4)%Z ->
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in let b:=balanced ka (remT ka 12 3) in
 Z.of_nat j=endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y) ->
 (Z.of_nat j mod 4=(widths ka+1) mod 4)%Z.
Proof.
 intros K C Band Y Wc y b E. pose proof (width_four ka K) as W0.
 pose proof (carry_four_l4 ka _ _ _ _ _ K C) as Cf.
 pose proof (ccU_R _ (lin3e38_sz.regP ka K) (chP ka K)) as Cu.
 pose proof (LpN_lin (2*PK ka+3)) as Ll.
 assert (Cp:(0<=ccUK ka)%Z) by (rewrite Cu;clear - Ll;lia).
 assert (Up:(0<=upperCost (upperP ka) s)%Z).
 { unfold upperCost. pose proof (LpN_lin (upperP ka)) as L2. clear - L2. lia. }
 assert (Q:(ccUK ka<=Z.of_nat (cycleRear ka 12 1 W))%Z).
 { unfold upperRemainder,gapUpper,afterChild in Y. clear - Y Up Cp. lia. }
 assert (G0:0<cycleRear ka 12 1 W).
 { unfold upperRemainder,gapUpper,afterChild in Y. clear - Y Up Cp. lia. }
 pose proof (upper_four ka s _ K Cf Y Q) as Uf. fold y in Uf.
 rewrite (cycle_four ka 12 1 W K G0),Wc in Uf.
 pose proof (high_four ka 12 1 K ltac:(vm_compute;discriminate)) as Hf. change (2+1) with 3 in Hf. fold b in Hf.
 assert (B0:(0<=b)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvg2_K ka K))))) (proj1 Band)).
 pose proof (OGPE_R _ (regP2 ka K)) as O. fold (upperP ka) in O.
 assert (D:(Z.of_nat (upperP ka) mod 4=0)%Z) by (unfold upperP,Pnx;clear - W0;lia).
 assert (M:(Z.of_nat (upperMass ka b y) mod 4=(Z.of_nat y+2) mod 4)%Z).
 { unfold upperMass. cbv zeta. rewrite Z2Nat.id by (clear - B0 O;lia). clear - Hf O D. lia. }
 destruct (mass_four z) as [tm Tm]. unfold endToken,endValue,dvValue,trainMass in E. cbv zeta in E.
 rewrite !lin3e213_train.fourS in E.
 revert E M Uf Tm. unfold trainMass. generalize (tlenN (dtsN z)) (upperMass ka b y). intros. clear - E M Uf Tm. lia.
Qed.
End Token.
Import lin3e607_class.
Definition tag28 n Fb R d lim src :=
 let ka:=level n in let z:=depthD ka in let e:=throughD ka z in
 let b:=balanced ka (remT ka 12 3) in
 exists f W s x u v j h, within lim h /\ (Z.of_nat j mod 4=(widths ka+1) mod 4)%Z /\
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 smallTrain ka z y f /\ highBand ka b /\
 (p4 (S e)<=Z.of_nat j /\ Z.of_nat f-power e<=Z.of_nat h /\
 Z.of_nat j=endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y) /\
 Z.of_nat h=Z.of_nat f-debtR e (endValue (qHigh ka) z (upperDebt ka b y)))%Z /\
 src -[tm]->+ underToken (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) j (trainE e h R).
Theorem preserve_return n Fb R d lim src : 4<=level n -> towerBudget (level n) d ->
 tag_join n Fb R d lim src -> tag28 n Fb R d lim src.
Proof.
 intros K Budget (f & W & s & x & u & v & Max & Wc & Far & C & V & Y & B & rho & a & Paid & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 set (l:=from_index (S n) Fb 28) in *. set (xs:=stripe ka 26 5) in *.
 set (b:=balanced ka (remT ka 12 3)) in *.
 pose proof (saved_train ka y f d Budget (proj1 Far) Y) as S0'.
 fold z in S0'. pose proof S0' as (Z0 & (L & H) & Low & Cap & Fund).
 assert (J:4100<=y).
 { pose proof (compare_p4 8 z ltac:(lia)) as Q. change (65536<=p4 z)%Z in Q. clear - Low Q. lia. }
 destruct (contact_band ka z b y rho a l xs (bigToken u v) (mk6 *> end_train z f R)
    ltac:(clear - K ka;lia) L B Paid ltac:(clear - J y;lia) Cap) as (Debt & Ready & Contact).
 destruct (train_stop (qHigh ka) z _ _ (highLeft l xs (bigToken u v)) f R Z0
   ltac:(lia) Debt Ready Fund) as (j & h & (A & Eq & T & F) & Last).
 exists f,W,s,x. exists u,v,j,h. split.
 { pose proof (debt_nonnegative (qHigh ka) z (upperDebt ka b y) ltac:(unfold scales4;(clear - H L Z0 ka z;lia)) (proj2 Debt)) as D0.
   unfold within in *. pose proof (fresh_mod (qHigh ka) z (upperDebt ka b y)) as Mod.
   clear - D0 F Max Mod. lia. }
 split;[refine (token_four ka z W s x j ltac:(clear - K;lia) C B _ Wc Eq);pose proof (lin3e213_train.four_pos z) as Z4;fold y;apply Nat2Z.inj_lt;clear - Low Z4;lia|]. split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact S0'|]. split;[exact B|]. split;[exact (conj A (conj T (conj Eq F)))|].
 eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Contact|exact Last].
Qed.
End lin3e607_train.

Module lin3e607_seed.
Import lin3r_rules lin3e216_room lin3e221_loop lin3e359_return lin3e366_join lin3e36_res lin3e371_drain lin3e371_row lin3e476_step lin3e491_instances
 lin3e500_price lin3e540_entry lin3e91_chain lin3e607_train lin3e607_rise lin3e602_seed lin3e607_joinv lin3e93_sweep lin3e607_class.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem tag_seed n src bare q lim :
 let ka:=level n in
 4<=ka -> tag28 n (Fb1R (S n)) (right_at bare q) (3*p4 (reserve_at bare q))%Z lim src ->
 exists h j c,within lim h /\ (Z.of_nat j mod 4=(widths ka+1) mod 4)%Z /\ src -[tm]->+ c /\ measuredSeed n bare q h j c.
Proof.
 intros ka K (f & W & s & x & u & v & j & h & Max & Cj & (Far & _) & _ & C & Sm & Band & (V & Cost & Val & _) & Path).
 set (R:=right_at bare q) in *. set (z:=depthD ka). set (E:=throughD ka z).
 fold ka z E in V,Path.
 assert (J:3<=j).
 { pose proof (compare_p4 1 (S E) ltac:(lia)) as H. change (4<=p4 (S E))%Z in H. clear - V H. lia. }
 destruct (store_train E h R j (right_finite bare q)) as (Rt & Stored & Eq).
 destruct (first_stripe false n (Fb1R (S n)) j (trainE E h R) Rt u v K C J (Eq ka))
   as (dst & Q & Next).
 exists h,j,dst. split;[exact Max|]. split;[exact Cj|]. split;[exact (progress_trans _ _ _ _ Path Q)|].
 split.
 - split;[exact V|]. rewrite Val. exact (train_price _ _ _ _ _ K Sm Band).
 - split.
   + apply first_credit. eapply Z.le_trans;[|exact Cost]. apply Z.sub_le_mono_r. exact Far.
   + exists Rt. exact (conj Stored Next).
Qed.
(* THE OPENING OF A LEVEL, every level from 4 on: from the front that the first sweep leaves to the start of the clock; the start number j has the class of the two pair widths + 1. *)
Theorem window_seed n src bare q lim : let ka:=level n in let d:=(3*p4 (reserve_at bare q))%Z in
 4<=ka -> (lin3e203_ret.power (lin3e359_end.next_size (lin3e35_kap.P0K ka))+2*lin3e203_ret.power (depthD ka)<=d)%Z -> lin3e371_tower.towerBudget ka d ->
 lin3e407_stack.regular_window_tag (S n) (Fb1R (S n)) (right_at bare q) d lim src ->
 exists h j c,within lim h /\ (Z.of_nat j mod 4=(widths ka+1) mod 4)%Z /\ src -[tm]->+ c /\ measuredSeed n bare q h j c.
Proof.
 intros ka d K B T P. assert (M:1<=S n) by lia. assert (E:ka=S (S n)+2) by (unfold ka,level;lia). rewrite E in B.
 assert (Pw:(lin3e203_ret.power (lin3e359_end.next_size (lin3e35_kap.P0K (S (S n)+2)))<=d)%Z).
 { assert (Z0:(0<=lin3e203_ret.power (depthD (S (S n)+2)))%Z) by (unfold lin3e203_ret.power;apply Z.pow_nonneg;lia). clear - B Z0. lia. }
 pose proof (stack_four (S n) _ _ _ _ _ M ltac:(unfold ka,level in K;unfold lin3e36_res.i0K;pose proof (Nat.div_mod (S (S n)+2) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S (S n)+2) 2 ltac:(lia));lia) Pw
   (lin3e407_stack.regular_four_more_tag (S n) _ _ _ _ _ M P)) as S0.
 pose proof (lin3e607_stack.preserve_odd (S n) _ _ _ _ _ ltac:(lia) S0) as O.
 pose proof (lin3e607_stack.preserve_saved (S n) _ _ _ _ _ ltac:(lia) B O) as V.
 pose proof (lin3e607_joinv.preserve_join n _ _ _ _ _ K V) as J.
 exact (tag_seed n src bare q lim K (lin3e607_train.preserve_return n _ _ _ _ _ K T J)).
Qed.
End Far.
End lin3e607_seed.

Module lin3zl4_start.
(* Level 4, the opening: from its first sweep to the start of the clock, with start number 1 mod 4. *)
Section S4_s4a.
Import Individual62 ES_v3 lin3r_rules lin3e35_kap lin3e52_e2 lin3e213_train lin3e96_ind lin3e91_chain lin3e197_guard lin3e206_toll lin3e358_entry
 lin3e407_stack lin3e607_parent lin3e93_sweep List Arith NArith ZArith Bool Lia.
Local Open Scope Z_scope.
Definition a2 : N := (4+3*e2_s+e2_n)%N.
Definition d2 : Z := 3*p4 63068.
Lemma form2_l4 : swForm (SwO (N.to_nat 63084) e2_s e2_n).
Proof. cbn [swForm]. split;[lia|]. split;apply N.leb_le;vm_compute;reflexivity. Qed.
Lemma rich : credit 0+d2<=Z.of_N a2.
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma d2nn : 0<=d2. Proof. unfold d2. pose proof (four_pos 63068). lia. Qed.
End S4_s4a.
Section S4_s6.
Import Individual62 ES_v3 lin3r_rules lin3e35_kap lin3e52_e2 lin3e213_train lin3e96_ind lin3e91_chain lin3e197_guard lin3e206_toll lin3e358_entry
 lin3e407_stack lin3e607_parent lin3e93_sweep List Arith NArith ZArith Bool Lia.
Local Open Scope Z_scope.
Lemma nn68 : N.to_nat 63068=63068%nat. Proof. vm_cast_no_check (eq_refl (N.to_nat 63068)). Qed.
Lemma res4 : lin3e476_step.reserve_at false (N.to_nat 63084)=N.to_nat 63068.
Proof. unfold lin3e476_step.reserve_at. cbv iota. lia. Qed.
Lemma d2eq : d2=3*p4 (lin3e476_step.reserve_at false (N.to_nat 63084)).
Proof. rewrite res4,nn68. reflexivity. Qed.
Lemma budgetA : (lin3e203_ret.power (lin3e359_end.next_size (P0K 4))+2*lin3e203_ret.power (lin3e366_join.depthD 4)<=d2)%Z.
Proof. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Lemma budgetB : lin3e371_tower.towerBudget 4 d2.
Proof. unfold lin3e371_tower.towerBudget. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Opaque N.to_nat.
End S4_s6.
(* The start number j of level 4 is 1 mod 4. *)
Section C4_s1.
Import Individual62 ES_v3 lin3r_rules lin3e52_e2 lin3e96_ind lin3e91_chain lin3e197_guard lin3e206_toll lin3e358_entry lin3e607_parent List Arith NArith
 ZArith Bool Lia lin3e35_kap lin3e36_res lin3e78_old lin3e356_width lin3e356_size lin3e21_res lin3e35_cst lin3e19_can lin3c7_cross lin3e407_stack
 lin3e213_train lin3e93_sweep lin3e607_class.
Local Open Scope Z_scope.
Local Notation tm := lin3r_rules.tm.
Lemma width0 : Z.of_nat (pair_width 4 0) mod 4=0.
Proof. rewrite pair_size. unfold chunkN,tokenN,Wk,wk,hk,Yk,Cn.
 rewrite (Cz_K 4 ltac:(lia)),!val_dig,!hOf_shift,<-!lowWL_eq. vm_cast_no_check (eq_refl 0). Qed.
Lemma width2 : Z.of_nat (pair_width 4 2) mod 4=0.
Proof. rewrite pair_size. unfold chunkN,tokenN,Wk,wk,hk,Yk,Cn.
 rewrite (Cz_K 4 ltac:(lia)),!val_dig,!hOf_shift,<-!lowWL_eq. vm_cast_no_check (eq_refl 0). Qed.
Lemma widths4 : widths 4 mod 4=0.
Proof. unfold widths. rewrite Nat2Z.inj_add,Z.add_mod,width0,width2 by discriminate. reflexivity. Qed.
Local Opaque pair_width.
Theorem start4c : exists gd h j c, Z.of_nat gd=minGap 0+(Z.of_N (4+3*e2_s+e2_n)%N-thrD 0) /\
  lin3e607_joinv.within (Z.of_nat gd,Z.of_nat gd mod 4) h /\ Z.of_nat j mod 4=1 /\
  swCfg 0 (SwO (N.to_nat 63084) e2_s e2_n) -[tm]->+ c /\
  lin3e602_seed.measuredSeed 0 false (N.to_nat 63084) h j c.
Proof.
 destruct (enter_regular 0 (N.to_nat 63084) e2_s e2_n d2 d2nn form2_l4 rich) as (gd & Run & G & Room).
 pose proof (lin3e607_parent.initial_parent 1 (Fb1R 1) gd (farS (FarO (N.to_nat 63084))) d2 (Z.of_nat gd,Z.of_nat gd mod 4) _ d2nn Room (conj (Z.le_refl _) eq_refl) eq_refl) as P.
 set (d3:=3*p4 (lin3e476_step.reserve_at false (N.to_nat 63084))). pose proof (d2eq:d2=d3) as D3.
 pose proof (eq_ind _ (fun z=>lin3e203_ret.power (lin3e359_end.next_size (P0K 4))+2*lin3e203_ret.power (lin3e366_join.depthD 4)<=z) budgetA _ D3) as A.
 pose proof (eq_ind _ (fun z=>lin3e371_tower.towerBudget 4 z) budgetB _ D3) as B. match type of P with lin3e407_stack.regular_window_tag ?m ?F ?R _ ?l ?x => pose proof (eq_ind _ (fun z=>lin3e407_stack.regular_window_tag m F R z l x) P _ D3) as P1 end.
 destruct (lin3e607_seed.window_seed 0 _ false (N.to_nat 63084) _ (le_n 4) A B P1) as (h & j & c & L & Cj & R & Ms).
 exists gd,h,j,c. split;[exact G|]. split;[exact L|]. split;[|split;[exact (progress_trans _ _ _ _ Run R)|exact Ms]].
 change (lin3e221_loop.level 0) with 4%nat in Cj. pose proof widths4 as W4. rewrite Cj,Z.add_mod,W4 by discriminate. reflexivity.
Qed.
End C4_s1.
End lin3zl4_start.
