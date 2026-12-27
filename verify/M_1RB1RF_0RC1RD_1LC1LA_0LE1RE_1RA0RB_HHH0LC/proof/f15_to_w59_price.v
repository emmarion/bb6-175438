(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e110_to_h08_path e115_to_e362_gate
 e131_to_f44_vnil e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry
 e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e252_to_e391_range e259_to_i38_budget e26_to_e485_digits
 e27_to_e28_merge e27_to_xv8_fall e308_factor_to_test e30_to_e40_chk e33_to_e115_p10 e343_to_e695_law e39_to_e365_tight e39_to_w08_pow
 e448_to_f23_slots e703_balance_to_balance e713_to_e722_cap e714_to_x04_gap e74_to_e196_spill e77_to_perf_ta e83_to_e89_tokj e84_to_e714_step
 e89_to_e701_range e92_to_e509_factor f14_to_v04_gain m1_to_m2_reent.
From L3 Require lin3e724_tok.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3f15_child.
Import lin3b2_rle lin3e20_zone lin3e213_pair lin3e222_pair lin3e223_place lin3e35_kap lin3f01_enter lin3e77_real lin3e136_foldv lin3e731_render
 lin3e51_wakef lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque trailIndex lin3e699_pin.measured.
Lemma older_item k g Rr :
 den (olderRuns k g Rr) 0inf=itemV (Bword (PK k) (N.of_nat g)) (den Rr 0inf).
Proof.
 rewrite older_runs. unfold olderGap,sizeM.
 replace (PEof (PK k)) with (S (2*PK k+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 unfold Bword,asItem. cbn. rewrite Nat2N.id. reflexivity.
Qed.
Definition rearPrice k cr :=
 bchk (2*PK k+3) (N.of_nat cr)=true /\
 (p4 (upperP k)<=Z.of_N (N.of_nat cr-bneed (2*PK k+3))<=64*p4 (upperP k))%Z.
End lin3f15_child.

Module lin3f16_gates.
Import lin3e223_cycle lin3e224_class lin3e308_gate lin3e308_test lin3e502_date lin3e525_relay lin3e699_guard lin3e699_bound lin3e699_space
 lin3e308_factor lin3e787_stop lin3e703_open.
Local Opaque lin3e83_law.Yq lin3e83_law.pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn lin3e699_pin.measured.
Lemma previous_gates k q :
 (6<=k)%nat -> lastTurn k=q -> (first_date k<=q)%nat ->
 gates k (20+8*q+8) (S (S (3+2*q))).
Proof.
 intros K <- F. set (q:=lastTurn k) in *.
 destruct (turn_spec k K) as (L & _ & Ok). fold q in L,Ok.
 assert (Q:(1<=q)%nat) by lia.
 pose proof (proj2 (gates_exact k (q-1) K ltac:(lia)) (Ok (q-1)%nat ltac:(lia))) as G.
 replace (20+8*(q-1+2))%nat with (20+8*q+8)%nat in G by lia.
 replace (3+2*(q-1+2))%nat with (S (S (3+2*q))) in G by lia. exact G.
Qed.
Lemma stopping_gates k q :
 (6<=k)%nat -> lastTurn k=q -> chooseStop k q=CrossFour ->
 baseGates k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K L S0. pose proof (stop_exact k q K L) as E. rewrite S0 in E.
 subst q. set (q:=lastTurn k) in *.
 destruct (turn_spec k K) as (Lr & _ & _). fold q in Lr.
 pose proof (mature_room k K).
 set (i:=(20+8*(q+2))%nat) in *. set (t:=(3+2*(q+2))%nat) in *.
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A) as V.
 destruct (four_amounts k i t ltac:(lia) A) as (_ & C & _).
 cbv zeta in E. destruct E as (One & Pay & Three & _).
 split;[|exact (conj Pay Three)].
 apply (merge_amount k i t ltac:(lia) (V i t ltac:(lia))).
 apply (crossing_amount k (i+4) (S t) ltac:(lia) (V (i+4)%nat (S t) ltac:(lia))) in Three.
 apply (crossing_amount k i t ltac:(lia) (V i t ltac:(lia))) in One.
 rewrite C in Three. lia.
Qed.
Lemma token_inputs_wide A p L O E b c x G :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 4*b<=A -> 0<=c -> c<=8*A -> 0<=x -> 4*x<=A ->
 G=(128*A+1)*b+O-4+4*c-(24*L-9*p-4)-(8*L-3*p-4) ->
 let w:=A*A in
 -64*w<=128*A*x+E-(G-4)<=64*w /\
 0<=(128*A+1)*x+O-3-(128*A*x+E)+(G-4)<=2048*w /\
 0<=2*p+3<=w.
Proof.
 intros A0 U V L0 B D X Y J K T H Eq w.
 assert (1000000*A<=A*A) by nia.
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) X). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Y).
 pose proof (Z.mul_nonneg_nonneg A x ltac:(lia) T). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold w. repeat split;lia.
Qed.
Lemma token_res_sum f p A x O E G z :
 f mod 4=0 -> (x+G) mod 4=0 -> O mod 4=2 -> E mod 4=0 ->
 15*(z-4)=22*f^2-120*(p+3)*(f+1)-127-30*f*(128*A*x+E-(G-4))+
 15*((128*A+1)*x+O-3-(128*A*x+E)+(G-4))+5*(2*f+12*p+55) ->
 z mod 4=3.
Proof.
 intros F X U V H.
 assert (E1:f=4*(f/4)) by (pose proof (Z.div_mod f 4 ltac:(lia));lia).
 rewrite E1,Z.mul_add_distr_r,Z.mul_1_l in H.
 pose proof (Z.div_mod (x+G) 4 ltac:(lia)).
 pose proof (Z.div_mod O 4 ltac:(lia)).
 pose proof (Z.div_mod E 4 ltac:(lia)).
 pose proof (Z.div_mod z 4 ltac:(lia)).
 pose proof (Z.mod_pos_bound z 4 ltac:(lia)).
 lia.
Qed.
End lin3f16_gates.

Module lin3f16_price.
Import lin3b1_jump lin3e0_fastphi lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e35_kap lin3e35_hcr lin3e38_sz
 lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place lin3e237_value lin3e238_poly lin3e722_cap lin3e722_gap lin3e105_skel lin3e123_chk lin3e724_tok
 lin3e724_poly lin3e221_blocks lin3e221_full lin3e222_child lin3e223_cycle lin3e223_token lin3e224_rear lin3e224_balance lin3e703_open
 lin3e703_balance lin3e92_inv lin3e92_crossz lin3e35_wok lin3e11_inv lin3e115_entry lin3f14_gap lin3f16_gates lin3e93_sweep.
Local Opaque p4.
Lemma merged_rem k i t :
 (3<=k)%nat -> mergeOK k i t ->
 let x:=remT k i (2+t) in 0<=x /\ 4*x<=4^Z.of_nat (PK k) /\ x mod 4=1.
Proof.
 intros K ((V & C) & Vh & B) x.
 destruct (remT_range k K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia) C) as (A1 & _).
 unfold bandR in B. apply Z.leb_le in B. fold x in A1,B.
 pose proof (remT_resH k K i (2+t) ltac:(lia) Vh) as Rs. fold x in Rs.
 pose proof (clK_m4 k K) as Cm.
 split;[lia|]. split;[lia|].
 pose proof (Z.div_mod x (mZ (hK k)) ltac:(pose proof (mZ_pos (hK k));lia)) as Dm.
 rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by lia.
 clear - Cm Dm. lia.
Qed.
Lemma enabled_rem k i t :
 (3<=k)%nat -> enables k i t ->
 let x:=remT k i (2+t) in 0<=x<=8*4^Z.of_nat (PK k).
Proof.
 intros K (V & C) x.
 destruct (remT_range k K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia) C) as (A1 & A2).
 fold x in A1,A2.
 pose proof (AP_top (PK k) ltac:(unfold PK;lia)) as T.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in T,A2 by lia. lia.
Qed.
Theorem carried_token k i t s m :
 (3<=k)%nat -> gates k i t -> carryData k i t s m ->
 let z:=Z.of_N (bigToken s m)-2 in
 4*p4 (upperP k)<=z<=32*p4 (upperP k) /\ z mod 4=3.
Proof.
 intros K G C z.
 pose proof (ordinary_gates k i t K G) as CG.
 destruct (base_data k i t s m K CG C) as (_ & Eq & _).
 destruct (base_rem k i t K (proj1 CG)) as (B1 & B2 & B3).
 destruct G as (_ & M2 & E3 & M4).
 destruct (merged_rem k _ _ K M2) as (b0 & b1 & b2).
 pose proof (enabled_rem k _ _ K E3) as c0.
 destruct (merged_rem k _ _ K M4) as (x0 & x1 & x2).
 change (2+S t)%nat with (S (2+t)) in *. change (2+S (S t))%nat with (S (S (2+t))) in *.
 rewrite B1 in b0,b1,b2. rewrite B2 in c0. rewrite B3 in x0,x1,x2.
 set (x:=remT k i (2+t)) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (proj1 R) as L. pose proof (A_big _ L) as A.
 unfold outputPsi,outputMass,deltaIn in Eq.
 pose proof (KR_R _ L) as Ekr. pose proof (UK_R _ L) as Euk.
 pose proof (og_full _ R) as Og. pose proof (OGPE_R _ L) as Ope.
 pose proof (og_digit _ R M) as Od.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;(clear;lia)).
 pose proof (n_A _ L) as nA. pose proof (L_A _ L) as LA.
 pose proof (third_ff (PK k)) as Ff. pose proof (next_y (PK k)) as Ny.
 unfold CD in Eq. unfold pc3 in Ff,Ny. change (Pnx (PK k)) with (upperP k) in Ny.
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) in Eq by (clear;lia).
 cbv zeta in Og,c0.
 set (Av:=4^Z.of_nat (PK k)) in *.
 set (O:=OGc (S (PK k)) (KR (PK k)) true) in *.
 set (E:=PEc (S (PK k)) (KR (PK k)) true) in *.
 set (f:=FF (2*PK k+3)) in *. set (Kr:=KR (PK k)) in *.
 set (Uk:=lin3d25_window.UoN (PK k)+lin3s6_kd.KdC (PK k)) in *.
 set (L0:=Z.of_N (LpN (PK k))) in *. set (p:=Z.of_nat (PK k)) in *.
 set (b:=fullR k x) in *. set (c:=placeR k x) in *. set (xx:=childR k x) in *.
 set (y:=p4 (upperP k)) in *.
 assert (P0:0<=p) by (unfold p;(clear;lia)).
 set (G:=(128*Av+1)*b+O-4+4*c-(24*L0-9*p-4)-(8*L0-3*p-4)).
 destruct (token_inputs_wide Av p L0 O E b c xx G A P0 nA LA Og Ope b0 b1
   (proj1 c0) (proj2 c0) x0 x1 eq_refl) as (Low & High & Size).
 assert (Eq2:15*(z-4)=22*f^2-120*((2*p+3)+3)*(f+1)-127-30*f*(128*Av*xx+E-(G-4))+
   15*((128*Av+1)*xx+O-3-(128*Av*xx+E)+(G-4))+5*(2*f+12*(2*p+3)+55)).
 { unfold z,G. rewrite Ekr,Euk in Eq. clear - Eq. lia. }
 assert (GG:(xx+G) mod 4=0).
 { unfold G. clear - b2 x2 Od.
   pose proof (Z.div_mod b 4 ltac:(lia)). pose proof (Z.div_mod xx 4 ltac:(lia)).
   pose proof (Z.div_mod O 4 ltac:((clear; lia))).
   pose proof (Z.div_mod (xx+((128*Av+1)*b+O-4+4*c-(24*L0-9*p-4)-(8*L0-3*p-4))) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (xx+((128*Av+1)*b+O-4+4*c-(24*L0-9*p-4)-(8*L0-3*p-4))) 4 ltac:(lia)).
   clear - Av H3 L0 O Od b b2 c p x x2 xx;lia. }
 split.
 - exact (token_poly (Av*Av) _ _ _ _ _ _ ltac:(clear - A;nia) Ff Size Low High Ny Eq2).
 - assert (F:f mod 4=0) by (rewrite Ff;(clear - A Av Ff f p; lia)).
   exact (token_res_sum _ _ _ _ _ _ _ _ F GG Od Pd Eq2).
Qed.
Import lin3e723_word lin3e131_tgw lin3e51_wakef lin3e368_origin lin3e213_pair lin3e220_choice lin3e502_date lin3e699_guard lin3e787_stop lin3f15_child
 lin3e93_sweep.
Local Opaque lastTurn.
Lemma saved_poly_wide A p L O E b a Y h z :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 4*b<=A -> 0<=a -> 4*a<=A ->
 2048*(A*A)<=Y -> 0<=h<=1024*(A*A) -> 3*Y<=z<=32*Y ->
 let g:=z-4+4*a-(24*L-9*p-4)-(8*L-3*p-4) in
 0<=g /\ Y<=g-4-(128*A*b+E-(-(14*p+36)))-4-h<=64*Y.
Proof.
 intros H U V J B F D M L0 W S0 C Z0 g.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) M).
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) D).
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold g. split;lia.
Qed.
Lemma word_cost P :
 (P mod 4=0)%nat ->
 let h:=Z.of_N (bneed (2*P+3)) in let A:=4^Z.of_nat P in
 0<=h<=1024*(A*A) /\ h mod 4=0.
Proof.
 intros D h A. unfold h. rewrite bneed_Z,LpF_eq.
 pose proof (pow4_L (2*P+3)) as E.
 replace (Z.of_nat (S (2*P+3))) with (4+(Z.of_nat P+Z.of_nat P)) in E by lia.
 rewrite !Z.pow_add_r in E by lia.
 change (4^4) with 256 in E. pose proof (LpN_lin (2*P+3)). unfold A. split;[split;lia|].
 apply Nat.mod_divide in D;[|lia]. destruct D as [w ->]. lia.
Qed.
(* the rear price at any gate pair: (bi,ui) made the token, (j,d) is the stop *)
Theorem rear_price_at k bi ui j d s mm :
 (3<=k)%nat -> gates k bi ui -> carryData k bi ui s mm -> baseGates k j d ->
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K G CD BG cr.
 destruct (carried_token k _ _ s mm K G CD) as ((T1 & T2) & T3).
 set (X:=bigToken s mm) in *.
 assert (U:3*p4 (upperP k)<=Z.of_N X).
 { assert (0<p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia). lia. }
 pose proof (base_rear k j d X K BG U) as Rear. cbv zeta in Rear. fold cr in Rear.
 destruct (base_rem k j d K BG) as (B1 & _).
 destruct BG as (M1 & M2 & _).
 assert (Q:(S (sizeM k)<=upperP k)%nat).
 { rewrite (proj1 (sizes_upper k)). unfold sizeM,PEof. lia. }
 destruct (lower_room k j d X K (proj1 M1) U) as (_ & Lw & _).
 destruct (ample_guard k (j+2) (S d) _ _ K M2 Q Lw) as (_ & Y).
 change (residueM k (j+2) (2+S d) (lowerGap k j d X)) with cr in Y.
 destruct (gap_child k (upperP k) cr K Q Y) as (_ & Z0 & _). rewrite Z0 in Rear.
 destruct (merged_rem k _ _ K M1) as (a0 & a1 & _).
 destruct (merged_rem k _ _ K M2) as (b0 & b1 & _).
 change (2+S d)%nat with (S (2+d)) in *. rewrite B1 in b0,b1.
 set (a:=remT k j (2+d)) in *. set (b:=fullR k a) in *.
 pose proof (regA_PL k 0 K) as R. change (PL k 0) with (PK k) in R.
 pose proof (scale_four k K) as M.
 pose proof (proj1 R) as L. pose proof (A_big _ L) as A.
 destruct (word_cost (PK k) M) as (Cost & Digit).
 pose proof (paid_space (PK k) ltac:(destruct L;(clear - H;lia))) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 destruct (saved_poly_wide _ _ _ _ _ b a _ _ (Z.of_N X-2) A (Nat2Z.is_nonneg (PK k))
   (n_A _ L) (L_A _ L) (og_full _ R) (OGPE_R _ L) b0 b1 a0 a1 Sp Cost ltac:(lia)) as (_ & Pr).
 unfold outputGap in Rear. rewrite <-(psiE0f_eq _ R) in Rear.
 pose proof (lin3e38_l1c.cOvK_4 k K) as Cv. rewrite Cv in Rear.
 rewrite (KR_R _ L) in Rear at 1. rewrite (UK_R _ L) in Rear. unfold psiE0f in Rear.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;(clear; lia)).
 assert (Md:exists w,Z.of_nat (PK k)=4*w).
 { apply Nat.mod_divide in M;[|(clear; lia)]. destruct M as [w E]. exists (Z.of_nat w). (clear - E; lia). }
 set (hh:=Z.of_N (bneed (2*PK k+3))) in *.
 assert (Ev:Z.of_N (N.of_nat cr-bneed (2*PK k+3))=Z.of_nat cr-hh).
 { unfold hh. (clear - A Digit Pd Pr Rear Sp T3 X a b cr d hh j; lia). }
 split.
 - split.
   + apply bchk_fz;[exact (child_length _ (proj1 (proj2 R)))|(clear - A Cost Ev Sp Y cr hh; lia)|]. unfold hh in *. (clear - A Cost Ev Sp Y cr; lia).
   + rewrite Ev. (clear - A Cost Digit Ev Pd Pr Rear Sp T3 X Y a b cr d hh j; lia).
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
   rewrite Ev. destruct Md as [w Md]. change (Z.of_nat 3) with 3.
   set (E:=PEc (S (PK k)) (KR (PK k)) true) in *. set (Av:=4^Z.of_nat (PK k)) in *.
   set (L0:=Z.of_N (LpN (PK k))) in *.
   pose proof (Z.div_mod E 4 ltac:((clear; lia))). pose proof (Z.div_mod hh 4 ltac:((clear; lia))).
   pose proof (Z.div_mod (Z.of_N X-2) 4 ltac:((clear; lia))).
   pose proof (Z.div_mod (Z.of_nat cr-hh) 4 ltac:((clear; lia))).
   pose proof (Z.mod_pos_bound (Z.of_nat cr-hh) 4 ltac:((clear; lia))).
   clear - Rear Md Pd Digit T3 H H0 H1 H2 H3. lia.
Qed.
Theorem rear_price k q s mm :
 (6<=k)%nat -> lastTurn k=q -> (first_date k<=q)%nat -> chooseStop k q=CrossFour ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K7 Last Fd Stop CD j d cr.
 assert (K:(3<=k)%nat) by lia.
 pose proof (previous_gates k q K7 Last Fd) as G.
 pose proof (stopping_gates k q K7 Last Stop) as BG.
 replace (20+8*(q+2))%nat with j in BG by (unfold j,firstIndex,origin;lia). fold d in BG.
 exact (rear_price_at k _ _ j d s mm K G CD BG).
Qed.
End lin3f16_price.

Module lin3h96_gap.
Import lin3e105_skel lin3e83_law lin3e92_crossz lin3e213_train lin3e221_blocks lin3e223_place lin3e223_cycle lin3e223_token lin3e224_rear
 lin3e227_relay lin3f16_price lin3e93_sweep.
Local Open Scope nat_scope.
Lemma cap_positive k : (0<capK k)%Z.
Proof.
 unfold capK,p2. rewrite Z.shiftl_1_l.
 pose proof (Z.pow_nonneg 2 (4*pK k+7) ltac:(lia)). lia.
Qed.
Theorem crossing_gap k i t s m :
 (3<=k)%nat -> gates k i t -> enables k (nextEight i) (twoExtra t) -> carryData k i t s m ->
 let w:=lowerGap k (nextEight i) (twoExtra t) (bigToken s m) in
 (2*p4 (upperP k)<=Z.of_nat w<=64*p4 (upperP k))%Z /\ rN (N.of_nat w)=3%nat.
Proof.
 intros K G En C w.
 destruct (carried_token k i t s m K G C) as ((Lo & Hi) & Md).
 destruct (lower_room k (nextEight i) (twoExtra t) (bigToken s m) K En ltac:(lia)) as (_ & L2 & E3).
 fold w in L2,E3.
 pose proof (cap_positive k) as Cp. pose proof (proj2 En) as T.
 pose proof (four_pos (upperP k)) as Fp.
 set (X:=Z.of_N (bigToken s m)) in *. set (Y:=p4 (upperP k)) in *.
 set (tk:=tokJ k (nextEight i) (2+twoExtra t)) in *.
 split;[clearbody X Y tk w;lia|].
 unfold rN.
 assert (R:(Z.of_nat w mod 4=3)%Z).
 { clearbody X Y tk w. clear - E3 Md.
   pose proof (Z.div_mod (X-2) 4 ltac:(lia)) as D1. rewrite Md in D1.
   pose proof (Z.div_mod (Z.of_nat w) 4 ltac:(lia)) as D2.
   pose proof (Z.mod_pos_bound (Z.of_nat w) 4 ltac:(lia)). lia. }
 assert (R2:Z.of_N (N.of_nat w mod 4)=3%Z) by (rewrite N2Z.inj_mod,nat_N_Z;exact R). lia.
Qed.
End lin3h96_gap.

Module lin3w59_price.
Import lin3b1_jump lin3e20_zone lin3e27_merge lin3e39_sz lin3e223_place lin3e722_cap lin3e105_skel lin3e222_child lin3e223_cycle lin3e223_token
 lin3e224_rear lin3e224_balance lin3e703_open lin3e703_balance lin3e723_word lin3e131_tgw lin3e51_wakef lin3e368_origin lin3e213_pair lin3e220_choice
 lin3e787_stop lin3f15_child lin3e722_gap lin3e222_guard lin3e222_pair lin3e221_blocks lin3e221_full lin3e92_crossz lin3e92_inv lin3e35_wok
 lin3e35_kap lin3e38_sz lin3e38_lvl lin3e42_fast lin3e37_lean lin3e9_inv lin3e9_unit lin3e93_sweep lin3f14_gap lin3f16_price.
Local Opaque lin3e699_guard.lastTurn p4 Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat
 N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e27_geo.vL
 lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem produced_res ka i t :
 (3<=ka)%nat -> mergeOK ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 Z.of_nat (produced ka i t) mod 4=3.
Proof.
 intros K ((V & C) & Vh & _) (U & D).
 pose proof (computed_gap ka i t K (conj V C) (conj U D)) as W. unfold cycleGap in W.
 change (valOK ka (i+2) (S (2+t))) in V.
 change (2+S t)%nat with (S (2+t)) in *.
 pose proof (remT_resH ka K (i+2) (S (2+t)) ltac:(lia) Vh) as Rs.
 pose proof (clK_m4 ka K) as Cm.
 assert (X1:remT ka (i+2) (S (2+t)) mod 4=1).
 { pose proof (Z.div_mod (remT ka (i+2) (S (2+t))) (mZ (hK ka)) ltac:(pose proof (mZ_pos (hK ka));lia)) as Dm.
   rewrite Rs in Dm. unfold mZ in Dm. rewrite Nat2Z.inj_succ,Z.pow_succ_r,<-Z.mul_assoc in Dm by lia.
   clear - Cm Dm. lia. }
 destruct (gap_constant ka K) as (_ & G3).
 rewrite W.
 set (x:=remT ka (i+2) (S (2+t))) in *. set (y:=remT ka (i+4) (S (2+t))) in *.
 set (c:=OGK ka-4-KKv ka-UKKv ka) in *.
 replace ((AvK ka+1)*x+OGK ka-4-KKv ka+4*y-UKKv ka) with (128*(4^Z.of_nat (PK ka)*x)+x+4*y+c) by (unfold c;ring).
 set (A:=4^Z.of_nat (PK ka)) in *. clearbody A x y c.
 pose proof (Z.div_mod x 4 ltac:(lia)). pose proof (Z.div_mod c 4 ltac:(lia)).
 pose proof (Z.div_mod (128*(A*x)+x+4*y+c) 4 ltac:(clear;lia)).
 pose proof (Z.mod_pos_bound (128*(A*x)+x+4*y+c) 4 ltac:(lia)).
 set (Ax:=A*x) in *. clearbody Ax. clear - Cm G3 H H2 Rs X1;lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP.
Theorem rear_price_base k i t s mm :
 (3<=k)%nat -> gates k i t -> carryData k i t s mm -> baseGates k (i+8) (S (S t)) ->
 let j:=(i+8)%nat in let d:=S (S t) in
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof. intros K G CD BG. exact (lin3f16_price.rear_price_at k i t (i+8) (S (S t)) s mm K G CD BG). Qed.
Theorem rear_price_four k q s mm :
 (3<=k)%nat -> gates k (20+8*q+8) (S (S (3+2*q))) ->
 carryData k (20+8*q+8) (S (S (3+2*q))) s mm ->
 stopSpec k (20+8*(q+2)) (3+2*(q+2)) MergeFour ->
 let j:=firstIndex false (18+4*q) in let d:=(3+2*(q+2))%nat in
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 rearPrice k cr /\ rN (N.of_nat cr-bneed (2*PK k+3))=3%nat.
Proof.
 intros K G CD Test j d cr.
 cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (M1 & M2 & E3 & _).
 assert (Ej:j=(20+8*q+8+8)%nat) by (unfold j,firstIndex,origin;lia).
 assert (Ed:d=S (S (S (S (3+2*q))))) by (unfold d;lia).
 assert (BG:baseGates k (20+8*q+8+8) (S (S (S (S (3+2*q)))))).
 { replace (20+8*q+8+8)%nat with (20+8*(q+2))%nat by lia.
   replace (S (S (S (S (3+2*q))))) with (3+2*(q+2))%nat by lia. exact (conj M1 (conj M2 E3)). }
 pose proof (rear_price_base k _ _ s mm K G CD BG) as P. cbv zeta in P.
 unfold cr. rewrite Ej,Ed. exact P.
Qed.
End lin3w59_price.
