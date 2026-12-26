From L3 Require lin3d25_window lin3e38_l1c lin3s6_kd.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e39_sz lin3e42_fast lin3e223_place lin3e237_value lin3e238_poly lin3e722_cap lin3e722_gap lin3e105_skel lin3e123_chk lin3e724_tok lin3e724_poly lin3e221_blocks lin3e221_full lin3e222_child lin3e223_cycle lin3e223_token lin3e224_rear lin3e224_balance lin3e703_open lin3e703_balance lin3e92_inv lin3e92_crossz lin3e35_wok lin3e11_inv lin3e115_entry lin3f14_gap lin3f16_gates lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;lia).
 pose proof (n_A _ L) as nA. pose proof (L_A _ L) as LA.
 pose proof (third_ff (PK k)) as Ff. pose proof (next_y (PK k)) as Ny.
 unfold CD in Eq. unfold pc3 in Ff,Ny. change (Pnx (PK k)) with (upperP k) in Ny.
 replace (Z.of_nat (2*PK k+3)) with (2*Z.of_nat (PK k)+3) in Eq by lia.
 cbv zeta in Og,c0.
 set (Av:=4^Z.of_nat (PK k)) in *.
 set (O:=OGc (S (PK k)) (KR (PK k)) true) in *.
 set (E:=PEc (S (PK k)) (KR (PK k)) true) in *.
 set (f:=FF (2*PK k+3)) in *. set (Kr:=KR (PK k)) in *.
 set (Uk:=lin3d25_window.UoN (PK k)+lin3s6_kd.KdC (PK k)) in *.
 set (L0:=Z.of_N (LpN (PK k))) in *. set (p:=Z.of_nat (PK k)) in *.
 set (b:=fullR k x) in *. set (c:=placeR k x) in *. set (xx:=childR k x) in *.
 set (y:=p4 (upperP k)) in *.
 assert (P0:0<=p) by (unfold p;lia).
 set (G:=(128*Av+1)*b+O-4+4*c-(24*L0-9*p-4)-(8*L0-3*p-4)).
 destruct (token_inputs_wide Av p L0 O E b c xx G A P0 nA LA Og Ope b0 b1
   (proj1 c0) (proj2 c0) x0 x1 eq_refl) as (Low & High & Size).
 assert (Eq2:15*(z-4)=22*f^2-120*((2*p+3)+3)*(f+1)-127-30*f*(128*Av*xx+E-(G-4))+
   15*((128*Av+1)*xx+O-3-(128*Av*xx+E)+(G-4))+5*(2*f+12*(2*p+3)+55)).
 { unfold z,G. rewrite Ekr,Euk in Eq. clear - Eq. lia. }
 assert (GG:(xx+G) mod 4=0).
 { unfold G. clear - b2 x2 Od.
   pose proof (Z.div_mod b 4 ltac:(lia)). pose proof (Z.div_mod xx 4 ltac:(lia)).
   pose proof (Z.div_mod O 4 ltac:(lia)).
   pose proof (Z.div_mod (xx+((128*Av+1)*b+O-4+4*c-(24*L0-9*p-4)-(8*L0-3*p-4))) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (xx+((128*Av+1)*b+O-4+4*c-(24*L0-9*p-4)-(8*L0-3*p-4))) 4 ltac:(lia)).
   lia. }
 split.
 - exact (token_poly (Av*Av) _ _ _ _ _ _ ltac:(clear - A;nia) Ff Size Low High Ny Eq2).
 - assert (F:f mod 4=0) by (rewrite Ff;lia).
   exact (token_res_sum _ _ _ _ _ _ _ _ F GG Od Pd Eq2).
Qed.
From L3 Require Import lin3e723_word lin3e131_tgw lin3e51_wakef lin3e368_origin lin3e213_pair lin3e220_choice lin3e502_date lin3e699_guard lin3e787_stop lin3f15_child lin3e93_sweep.
Local Open Scope Z_scope.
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
Theorem rear_price k q s mm :
 (7<=k)%nat -> lastTurn k=q -> (first_date k<=q)%nat -> chooseStop k q=CrossFour ->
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
 pose proof (paid_space (PK k) ltac:(destruct L;lia)) as Sp. rewrite p4_eq in Sp.
 change (Pnx (PK k)) with (upperP k) in Sp.
 destruct (saved_poly_wide _ _ _ _ _ b a _ _ (Z.of_N X-2) A (Nat2Z.is_nonneg (PK k))
   (n_A _ L) (L_A _ L) (og_full _ R) (OGPE_R _ L) b0 b1 a0 a1 Sp Cost ltac:(lia)) as (_ & Pr).
 unfold outputGap in Rear. rewrite <-(psiE0f_eq _ R) in Rear.
 pose proof (lin3e38_l1c.cOvK_4 k K) as Cv. rewrite Cv in Rear.
 rewrite (KR_R _ L) in Rear at 1. rewrite (UK_R _ L) in Rear. unfold psiE0f in Rear.
 assert (Pd:PEc (S (PK k)) (KR (PK k)) true mod 4=0) by (rewrite <-(PEf_eq _ R);unfold PEf;lia).
 assert (Md:exists w,Z.of_nat (PK k)=4*w).
 { apply Nat.mod_divide in M;[|lia]. destruct M as [w E]. exists (Z.of_nat w). lia. }
 set (hh:=Z.of_N (bneed (2*PK k+3))) in *.
 assert (Ev:Z.of_N (N.of_nat cr-bneed (2*PK k+3))=Z.of_nat cr-hh).
 { unfold hh. lia. }
 split.
 - split.
   + apply bchk_fz;[exact (child_length _ (proj1 (proj2 R)))|lia|]. unfold hh in *. lia.
   + rewrite Ev. lia.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
   rewrite Ev. destruct Md as [w Md]. change (Z.of_nat 3) with 3.
   set (E:=PEc (S (PK k)) (KR (PK k)) true) in *. set (Av:=4^Z.of_nat (PK k)) in *.
   set (L0:=Z.of_N (LpN (PK k))) in *.
   pose proof (Z.div_mod E 4 ltac:(lia)). pose proof (Z.div_mod hh 4 ltac:(lia)).
   pose proof (Z.div_mod (Z.of_N X-2) 4 ltac:(lia)).
   pose proof (Z.div_mod (Z.of_nat cr-hh) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (Z.of_nat cr-hh) 4 ltac:(lia)).
   clear - Rear Md Pd Digit T3 H H0 H1 H2 H3. lia.
Qed.
