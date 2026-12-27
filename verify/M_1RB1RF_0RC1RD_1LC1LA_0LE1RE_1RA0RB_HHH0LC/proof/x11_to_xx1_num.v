(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e239_to_e506_start e259_to_i38_budget
 e26_to_e485_digits e331_pack_to_pack e39_to_e365_tight e445_to_i49_final e448_to_f23_slots e491_to_e706_join e51_to_e111_item e51_to_e93_frz
 e648_to_x93_return e674_to_i47_put e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e735_band_to_full
 e741_to_v11_wordall e77_to_perf_ta e84_to_e714_step e93_to_e612_life f14_to_v16_word f17_to_h93_rows i03_to_v13_slot i03_to_zf0_contact
 m1_to_m2_reent v07_to_xb8_zeron v07_to_xs8_lad x48_to_xw8b_two xd0_to_zg_restnum xw2_to_xw2_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x11_debris.
Import lin3b2_rle lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e111_int lin3e123_tg lin3e331_unit lin3e525_tick lin3e707_train lin3e714_reserve
 lin3e77_real lin3e17_ret lin3e105_skel lin3f10_guard lin3f23_read lin3e707_cost lin3f27_link lin3e714_step lin3h97_link lin3e93_sweep lin3e714_train
 lin3i42_link lin3i03_meter lin3v13_slot.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Lemma p4_mono a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
End lin3x11_debris.

Module lin3x11_rowm.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e716_iter lin3e725_tag lin3e727_six lin3f10_guard lin3f27_link lin3f27_fold
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i44_tape lin3v11_tierows lin3v13_scan lin3x11_debris.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition rowGuardM mg d r u h m (f:gfront) lo hi :=
 let P:=dP d in let t:=m-u in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ (0<t -> lin3h97_row.rowOK d r u) /\
 guardsV d r u h t /\ pricesFit d r m c /\
 gapsOKG f c /\ (0<t -> snd (gapsG f c)=3 /\ fst (gapsG f c)<>FV) /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u m+3<=limit P.
End lin3x11_rowm.

Module lin3xu3_core.
(* The reading behind the shorter child, for every route.
   Tape: two markers C0 and G, the frozen child word of size 2P+2 (WOv (2P+3)), the rest g1 of the fee; then either nothing more of this row (case I) or the older frozen word of size 2P+3 (case II).
   x = the head digit the register carries on KE / KV: x = 1 on the pinch, the fold and the line (step relation StepM), x = 0 on the child (StepOKL).  No stop, no root, no row, no level. *)
Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read
 lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle
 lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons lin3e131_tgw
 lin3e735_band lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep.
Local Opaque p4 BQ.
Definition StepX (x:nat) := match x with 0 => lin3f79_base.StepOKL | _ => StepM end.
Lemma StepX_trans x s o1 a1 s1 o2 a2 s2 : StepX x s o1 a1 s1 -> StepX x s1 o2 a2 s2 -> StepX x s (fun r=>o1 (o2 r)) (a1+a2) s2.
Proof. destruct x;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _)|exact (StepM_trans _ _ _ _ _ _ _)]. Qed.
Lemma itemX x s it d : vitemV s it=Some d -> StepX x s (itemV it) (ilenV1 it) d.
Proof. intro H. destruct x;[exact (lin3f79_base.vitemVC_okL _ _ _ H)|exact (vitemVM_ok _ _ _ H)]. Qed.
(* the child register's length law through a zero word *)
Section Law.
Local Open Scope Z_scope.
Local Opaque lval.
Lemma cellsE p g2 : (1<=p)%nat -> (bnE p<=g2)%N ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bnE p)+16*Z.of_N (6*LpN p)+1000.
Proof.
 intros Hp Hg. pose proof (lin3e98_frz0.frz_room0 p) as HN.
 unfold fzBL. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *. pose proof (Lp_ge p). unfold bnE in *. rewrite LpN_eq. lia.
Qed.
Lemma vfrz0n_law s p g2 s1 W G : vfrz0n s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL p (N.to_nat (g2-bnE p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold vfrz0n in H. cbv zeta in H.
 brk H;props;match goal with E:(bnE p<=?g2)%N=true |- _ => apply N.leb_le in E;pose proof (cellsE p g2 ltac:(assumption) E) end;
 getS H s1;fin2 HH q.
Qed.
End Law.
Theorem zeroN_motion s p g a : vzeroN s p g=Some a ->
 lin3f79_base.StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 intro H0. pose proof H0 as H. unfold vzeroN in H.
 destruct (vfrz0n s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 pose proof (lin3f79_base.StepOKL_trans u _ _ v _ _ a (lin3f79_base.vtrainC_okL (dtsN p) u v E2) (lin3f79_base.vendC_okL v false (g-bnE p) a H)) as B.
 apply lin3f79_base.StepOKL_intro;[exact (zeroN_run s p g a H0)|].
 intros W G HR. destruct (vfrz0n_ok s p g u E1 W G HR (const S0) 0 (const S0)) as (W1 & G1 & n1 & HR1 & _).
 pose proof (vfrz0n_law s p g u W G E1 HR) as F1. pose proof (lin3f79_base.StepOKL_law _ _ _ _ _ _ B HR1) as L2.
 rewrite fbL_len in F1. unfold Law in *. change (length (endc false)) with 14 in L2. lia.
Qed.
(* the older frozen word (size 2P+3) entered from K1 with residue 1, for either head digit h *)
Lemma wake_h r X h q p s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=Z.of_N (6*LpN p)<=X)%Z ->
 bchk p g=true -> margin r X K1 h q 1 s ->
 exists a,vfrzW s p g=Some a /\ pW s p=p /\ bnW s p=bneed p /\ margin r X K1 (flipH h) (if Nat.eqb h 1 then S q else q) 0 a.
Proof.
 intros R A Q C [L U] G F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 destruct F as (-> & E & -> & H).
 assert (Y:bres I=1) by (unfold bokP in H;lia).
 destruct (frz1F_mg Hd q I p m ltac:(lia) M B L Y) as (a & J & T & V).
 exists a. unfold vfrzW,pW,bnW,isW. rewrite Y,G. cbn [Nat.eqb].
 split;[exact J|]. split;[reflexivity|]. split;[reflexivity|]. split.
 - pose proof (frz1F_sk _ _ _ _ _ J Y) as Fits. rewrite E in Fits. exact Fits.
 - eexists. split;[exact T|]. unfold keep in *. cbn [isV] in *. lin3xs6_rel.resc.
Qed.
Lemma train_h r P h p q s :
 (1<=r)%Z -> 128<=P -> 1<=p<=P -> 64<=q -> q+p<=limit P -> margin r (p4 P) K1 h q 0 s ->
 exists d,vtrain s (dtsN p)=Some d /\ margin r (p4 P) K1 h (q+p) 2 d.
Proof.
 intros R L J Q U F. destruct p as [|p];[lia|].
 destruct (bank_marker r (p4 P) K1 h q 0 s (6*lin3e0_fastphi.LpF p)%N R
   (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q
   ltac:(discriminate) F (N2Z.is_nonneg _) (proj2 (six_bound _ _ ltac:(exact (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) (proj2 J))))))
   as (u & E & H).
 rewrite lin3e111_int.six_res in H. replace (q+S p) with (S q+p) by lia.
 cbn [vtrain dtsN]. rewrite E.
 exact (scale_six r P K1 h p R L ltac:(discriminate) ltac:(lia) (S q) u ltac:(lia) ltac:(lia) H).
Qed.
Lemma close_h r X h q s g :
 (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=X)%Z -> (BQ q<=Z.of_N g<=64*X)%Z -> margin r X K1 h q 2 s ->
 exists a,vend s false g=Some a /\ margin r X KV h (q+3) (rN g) a.
Proof.
 intros R A Q C [L U] F.
 destruct (bounds r _ _ _ _ _ _ R A C F) as (m & M & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I].
 pose proof F as (-> & _ & -> & H).
 assert (K:kend (K1,h,q,2) false (rN g)=Some (KV,h,3+q,rN g)) by reflexivity.
 destruct (vend_mg K1 Hd q I false g m ltac:(lia) M B L (kend_law _ _ _ _ _ _ _ _ K H)) as (a & E & J & T).
 exists a. split;[exact E|]. split.
 - replace (q+3) with (3+q) by lia. eapply vend_sk;[exact E|exact F|exact K].
 - eexists. split;[exact J|]. unfold keep,endM,endR in *. cbn [isV] in *. exact (lin3xs6_rel.end_marginF r X _ _ _ _ 64 _ R A U (Z.le_refl (256*X)) ltac:(lia) T D).
Qed.
Theorem lone_word r P h q s g : let p:=2*P+3 in h<=1 ->
 (1<=r)%Z -> 128<=P -> P mod 4=0 -> ChSz P -> 64<=q -> q+1<=limit P ->
 priceB P g -> residueB P g=3 -> margin r (p4 (Pnx P)) K1 h q 1 s ->
 exists a,vitemV s (Bword P g)=Some a /\ margin r (p4 (Pnx P)) KV (1-h) (q+h+p+3) 3 a.
Proof.
 intros p H1 R L D Word Q U B T H.
 destruct (long_price P q L ltac:(lia)) as ([A C] & E).
 destruct (long_price P (q+h) L ltac:(lia)) as ([_ A0] & E1).
 destruct (spare_cost _ L) as [[Y F] G].
 destruct (full_cost _ _ L D B T) as (J & W & Z0). fold p in A,A0,C,E,E1,Y,F,G,J,W,Z0.
 assert (I:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ I) as X.
 destruct (wake_h r (p4 (Pnx P)) h q p s g R X Q ltac:(lia) ltac:(lia)
   (bchk_fz _ _ (child_length _ Word) ltac:(lia) J) H) as (a & Eq & Pw & Bw & Next).
 assert (Next1:margin r (p4 (Pnx P)) K1 (1-h) (q+h) 0 a).
 { destruct h as [|[|h]];[| |clear -H1;lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_1_r];exact Next. }
 destruct (train_h r _ (1-h) p (q+h) a R I ltac:(unfold Pnx,p;lia) ltac:(lia) ltac:(lia) Next1) as (d & V & Last).
 destruct (close_h r _ (1-h) (q+h+p) d (g-bneed p)%N R X ltac:(lia) ltac:(lia) ltac:(lia) Last) as (y & O & End).
 rewrite Z0 in End. exists y. split;[|exact End].
 cbn [vitemV vitemW Bword asItem vobjW]. fold p. rewrite Eq,Pw,Bw,V. exact O.
Qed.
(* the frozen child word entered on KE with residue 0, for either register *)
Theorem child_word x r P p q s g : x<=1 ->
 rOK r -> 128<=P -> 1<=p<=P -> 66<=q -> q+p+1<=limit P ->
 (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z -> (bnE p<=g)%N ->
 (BQ (q+p)<=Z.of_N (g-bnE p))%Z -> (BQ (q+p+1)<=Z.of_N (g-bnE p)<=64*p4 P)%Z ->
 margin r (p4 P) KE x q 0 s ->
 exists len a,StepX x s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) len a /\ margin r (p4 P) K1 (1-x) (q+p+2+x) (rN (g-bnE p)) a.
Proof.
 intros X01 R0 L J Q U Rm Sc G Bm Gp H. destruct x as [|[|x]];[| |exfalso;clear -X01;lia].
 - destruct (zeroN_word r P p q s g R0 L J ltac:(lia) ltac:(lia) Rm Sc G ltac:(lia) H) as (a & W & M).
   exists (length (fzBL p (N.to_nat g))),a. split;[exact (zeroN_motion _ _ _ _ W)|]. rewrite Nat.add_0_r. exact M.
 - destruct (zero_word r P p q s g R0 L J Q U Rm Sc G Gp H) as (a & W & M).
   exists (length (fzBL p (N.to_nat g))),a. split;[exact (zero_motion _ _ _ _ W)|]. replace (q+p+2+1) with (q+p+3) by lia. exact M.
Qed.
(* the register in front of the two markers: KE at size q, or (behind a tight row) KV at size q+1 *)
Definition frontX (x:nat) mg P q s : Prop := margin mg (p4 P) KE x q 3 s \/ margin mg (p4 P) KV x (S q) 3 s.
End lin3xu3_core.

Module lin3xw8_pick.
(* Which rung of the KE ladder takes a rest g1. Pure arithmetic, no machine.
   needR P = need of the word of size p = 2P + 2; d = needR P - g1 the missing room; eW P w g1 = g1 + 8 LpN w - needR P, written e below.
   thinRest P g1: the explicit thin set, with E0 = 4^(P/2):
    (a) -4^P < d <= 0: the rest holds the word with less than X to spare;
    (b) 0 < d < 2 LpN (P/2) + 11: the word misses so little that the small register would live below level P/2;
    (c) some w in [P/2, 2P+2] with e <= 6 LpN w - 11 and either e < E0 (and e > -13, or w = 2P+2), or 3 LpN w - 12 < e < 3 LpN w + 5 w.
   pick: either thinRest, or (if g1 - need = 1 mod 4 when g1 > 0, the residue of the root) the rest holds the word with X to spare (lin3xv7_num.roomAt),
   or some rung w >= P/2 takes it (kwB, e >= E0). *)
Import List lin3b1_jump lin3s7_blk lin3e93_sweep lin3e105_skel lin3v07_zero lin3e20_zone.
Local Open Scope Z_scope.
Local Opaque p4.
Definition needR P : Z := Z.of_N (bnE (2*P+2)).
Definition eW P w g1 : Z := Z.of_N g1+8*Z.of_N (LpN w)-needR P.
Lemma lp_mono a b : (a<=b)%nat -> Z.of_N (LpN a)<=Z.of_N (LpN b).
Proof. intro H. pose proof (lin3xu9_mark.label_mono a b H). lia. Qed.
End lin3xw8_pick.

Module lin3xw8b_num.
(* Which rung of the KE ladder takes a rest g1, with floors of polynomial size. Pure arithmetic, no machine.
   thinF P = 2048 (limit P + 2)^4, limit P = (4P+16)^2: a bound of the cost BQ of every register size the walk meets (cost_F), below 4^(P/2)/1000
   (F_half).
   lowW w = 16 w^2 + 32 w + 28: the floor of lin3w58_desc.bandR at the level w (a bound of the life of the small register, not of the main register).
   needR, eW as in lin3xw8_pick; e = g1 + 8 LpN w - need.
   thin7 P g1, the explicit thin set:
    (a) g1 < thinF P: almost nothing is left of the fee;
    (b) - thinF P < need - g1 < 2 thinF P: the rest holds the word, or misses it, by less than the cost of the register;
    (c) some w with thinF P <= 6 LpN w and w <= 2P + 2, e <= 6 LpN w - 11, and either w <= 2P + 1 and -13 < e < lowW w, or 3 LpN w - 12 < e < 3 LpN w + 5
   w.
   Every window has polynomial width in P. pick7: thin7, or the rest holds the word with thinF P to spare, or some rung takes it. *)
Import List lin3b1_jump lin3s7_blk lin3e93_sweep lin3e105_skel lin3v07_zero lin3e20_zone lin3xw8_pick.
Local Open Scope Z_scope.
Local Notation BQ := lin3e111_marg.BQ.
Local Opaque p4.
Definition thinF P : Z := 2048*(Z.of_nat (lin3e714_train.limit P)+2)^4.
Definition lowW (w:nat) : Z := 16*(Z.of_nat w*Z.of_nat w)+32*Z.of_nat w+28.
Lemma cost_F P q : (q<=lin3e714_train.limit P)%nat -> BQ q<=thinF P.
Proof.
 intro H. pose proof (lin3e123_tg.BQ_poly q) as B. unfold thinF.
 assert (M:(Z.of_nat q+2)^4<=(Z.of_nat (lin3e714_train.limit P)+2)^4) by (apply Z.pow_le_mono_l;lia). lia.
Qed.
Lemma F_half P : (512<=P)%nat -> 1000*thinF P<=p4 (P/2).
Proof.
 unfold thinF,lin3e714_train.limit. intro L. set (y:=(P/2)%nat). set (z:=(y/2)%nat). set (q:=((4*P+16)^2)%nat).
 assert (Dv:(P<=4*z+3 /\ 128<=z)%nat).
 { pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)). pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). unfold z,y in *. lia. }
 pose proof (lin3e123_tg.pow4_grow z ltac:(lia)) as A. change (2^43) with 8796093022208 in A.
 pose proof (lin3e707_cost.half_square y) as D. fold z in D. cbv zeta in D.
 assert (N:Z.of_nat q+2<=400*(Z.of_nat z+2)^2).
 { assert (T:(4*P+16+1<=20*(z+2))%nat) by lia. unfold q. rewrite Nat.pow_2_r,Nat2Z.inj_mul.
   assert (S1:(Z.of_nat (4*P+16)+1)^2<=(20*(Z.of_nat z+2))^2) by (apply Z.pow_le_mono_l;lia). clear A D. set (w:=Z.of_nat (4*P+16)) in *. (clear - T w z; nia). }
 assert (B:(Z.of_nat q+2)^4<=(400*(Z.of_nat z+2)^2)^4) by (apply Z.pow_le_mono_l;lia).
 assert (C:0<=(Z.of_nat z+2)^4) by (apply Z.pow_nonneg;lia).
 assert (Sq:(8796093022208*(Z.of_nat z+2)^4)*(8796093022208*(Z.of_nat z+2)^4)<=2*p4 z*(2*p4 z)) by (apply Z.mul_le_mono_nonneg;(clear - A Dv N q y z;lia)).
 replace ((400*(Z.of_nat z+2)^2)^4) with (25600000000*((Z.of_nat z+2)^4*(Z.of_nat z+2)^4)) in B by ring.
 replace (2*p4 z*(2*p4 z)) with (4*(p4 z*p4 z)) in Sq by ring. rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
(* the floor of the small register at any level of the ladder is below the cost of the main register *)
Lemma low_F P w : (w<=2*P+2)%nat -> 1000<=thinF P /\ lowW w<=thinF P.
Proof.
 intro H. unfold thinF,lowW,lin3e714_train.limit. rewrite Nat.pow_2_r,Nat2Z.inj_mul. set (u:=Z.of_nat (4*P+16)*Z.of_nat (4*P+16)+2).
 assert (U:2<=u /\ Z.of_nat w*Z.of_nat w+Z.of_nat w<=u) by (unfold u;nia).
 assert (V:8*u<=u^4). { replace (u^4) with (u*(u*(u*u))) by ring. assert (4<=u*u) by nia. assert (8<=u*(u*u)) by (clear - H H0 U u;nia). (clear - u; nia). }
 lia.
Qed.
Lemma polyL_low w : Z.of_nat (lin3w58_life.polyL w+12*w)=2*lowW w.
Proof. unfold lowW,lin3w58_life.polyL,lin3e93_frz.mf. nia. Qed.
(* the lowest rung whose refrozen word is long enough for the register *)
Lemma lowest F : forall n,F<=6*Z.of_N (LpN n) -> exists w,(w<=n)%nat /\ F<=6*Z.of_N (LpN w) /\ (w=0%nat \/ 6*Z.of_N (LpN (w-1))<F).
Proof.
 induction n as [|n IH];intro H;[exists 0%nat;split;[lia|split;[exact H|left;reflexivity]]|].
 destruct (Z_le_gt_dec F (6*Z.of_N (LpN n))) as [A|A];[destruct (IH A) as (w & W & B);exists w;split;[lia|exact B]|].
 exists (S n). split;[lia|]. split;[exact H|right]. replace (S n-1)%nat with n by lia. lia.
Qed.
Lemma half_L w : p4 w<=6*Z.of_N (LpN w).
Proof. pose proof (lin3e35_hcr.pow4_L w) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3e111_conv.p4_pos w). lia. Qed.
Lemma low_rung P : (512<=P)%nat -> exists w,(2<=w<=P/2)%nat /\ thinF P<=6*Z.of_N (LpN w) /\ 2*Z.of_N (LpN w)+11<=2*thinF P.
Proof.
 intro L. pose proof (F_half P L) as H. pose proof (half_L (P/2)) as H2. destruct (low_F P 0 ltac:(lia)) as (K & _).
 destruct (lowest (thinF P) (P/2) ltac:(lia)) as (w & W & A & B).
 assert (W2:(2<=w)%nat).
 { destruct w as [|[|w]];[exfalso;change (Z.of_N (LpN 0)) with 1 in A;lia|exfalso;change (Z.of_N (LpN 1)) with 5 in A;lia|lia]. }
 exists w. split;[lia|]. split;[exact A|]. destruct B as [B|B];[lia|]. replace w with (S (w-1)) by lia. rewrite LpN_S. lia.
Qed.
Definition midW w (e:Z) : Prop := 3*Z.of_N (LpN w)-12<e<3*Z.of_N (LpN w)+5*Z.of_nat w.
(* A ladder of any top rung n = S m <= 2P + 2 and any need N of the word: e = g1 + 8 LpN w - N. thinL is its thin set; pickL : thinL, or room, or a rung
   takes the rest. Instances: KE (n = 2P + 2, N = needR: thin7, pick7) and K1 (n = 2P + 1, N = needG: lin3xz6_num.thinG, pickG). *)
Section Ladder.
Variables (P n m:nat) (B0:Z) (g1:N).
Definition eL w : Z := Z.of_N g1+8*Z.of_N (LpN w)-B0.
Definition thinL : Prop :=
 let d:=B0-Z.of_N g1 in
 Z.of_N g1<thinF P \/ (-thinF P<d<2*thinF P) \/
 exists w,thinF P<=6*Z.of_N (LpN w) /\ (w<=n)%nat /\ eL w<=6*Z.of_N (LpN w)-11 /\
  (((w<=m)%nat /\ -13<eL w<lowW w) \/ midW w (eL w)).
Definition goodL w : Prop := lowW w<=eL w<=6*Z.of_N (LpN w)-11 /\ ~midW w (eL w) /\ (w=n -> thinF P<=eL w).
Hypotheses (Hm:n=S m) (Hl:(P/2<=n)%nat) (Hu:(n<=2*P+2)%nat) (Nd:B0=8*Z.of_N (LpN n)-6*Z.of_nat P-4).
Lemma eL_down w : eL w=eL (S w)-6*Z.of_N (LpN (S w))-2.
Proof. unfold eL. rewrite LpN_S. lia. Qed.
Lemma descendL w0 : (2<=w0)%nat -> 2*Z.of_N (LpN w0)+11<=B0-Z.of_N g1 -> thinF P<=Z.of_N g1 ->
 forall i,(w0+i<=n)%nat -> (-13<eL (w0+i) \/ (w0+i=n)%nat) ->
 (exists w,(w0<=w<=n)%nat /\ eL w<=6*Z.of_N (LpN w)-11 /\ (((w<=m)%nat /\ -13<eL w<lowW w) \/ midW w (eL w))) \/ (exists w,(w0<=w<=n)%nat /\ goodL w).
Proof.
 intros W2 D1 G. induction i as [|i IH];intros Wi Hi.
 all:match goal with _:_ \/ (?a=_)%nat |- _ => set (w:=a) in * end.
 all:assert (Top:w=(n)%nat -> thinF P<=eL w) by (intro Ew;unfold eL;rewrite Ew,Nd;lia).
 all:assert (Stop:eL w<=6*Z.of_N (LpN w)-11 ->
   (exists w,(w0<=w<=n)%nat /\ eL w<=6*Z.of_N (LpN w)-11 /\ (((w<=m)%nat /\ -13<eL w<lowW w) \/ midW w (eL w))) \/ (exists w,(w0<=w<=n)%nat /\ goodL w)).
 1,3:intro E;destruct (Z_lt_ge_dec (eL w) (lowW w)) as [B|B].
 1,3:left;exists w;(split;[unfold w in *;(clear - Wi;lia)|split;[exact E|left]]);destruct Hi as [Hi|Hi];[|exfalso;destruct (low_F P w ltac:(clear - Hi Hu w;lia)) as (_ & LF);specialize (Top Hi);(clear - B LF Top w;lia)];
   (split;[|(clear - B Hi w;lia)]);destruct (Nat.eq_dec w (n)) as [Ew|Ew];[exfalso;destruct (low_F P w ltac:(clear - Ew Hu w;lia)) as (_ & LF);specialize (Top Ew);(clear - B LF Top w;lia)|(clear - Ew Hm Wi w;lia)].
 1,2:destruct (Z_lt_ge_dec (3*Z.of_N (LpN w)-12) (eL w)) as [M1|M1];[destruct (Z_lt_ge_dec (eL w) (3*Z.of_N (LpN w)+5*Z.of_nat w)) as [M2|M2]|].
 1,4:left;exists w;(split;[unfold w in *;lia|split;[exact E|right;unfold midW;lia]]).
 1-4:right;exists w;(split;[unfold w in *;(clear - Wi;lia)|split;[(clear - B E w;lia)|split;[unfold midW;lia|exact Top]]]).
 - apply Stop. unfold w in *. rewrite Nat.add_0_r in *. unfold eL. lia.
 - destruct (Z_le_gt_dec (eL w) (6*Z.of_N (LpN w)-11)) as [E|E];[exact (Stop E)|].
   apply IH;[lia|left]. assert (Ew:w=S (w0+i)) by (unfold w;lia). rewrite Ew in E. rewrite (eL_down (w0+i)). lia.
Qed.

Theorem pickL : (512<=P)%nat -> ((0<Z.of_N g1)%Z -> (Z.of_N g1-B0) mod 4=1) ->
 thinL \/ (B0+thinF P<=Z.of_N g1 /\ (Z.of_N g1-B0) mod 4=1) \/ exists w,thinF P<=6*Z.of_N (LpN w) /\ (2<=w<=n)%nat /\ goodL w /\ eL w mod 2=1.
Proof.
 intros L Res. destruct (low_F P 0 ltac:(lia)) as (K & _).
 destruct (Z_lt_ge_dec (Z.of_N g1) (thinF P)) as [G|G];[left;left;exact G|]. specialize (Res ltac:(lia)).
 destruct (Z_le_gt_dec (B0-Z.of_N g1) (-thinF P)) as [D|D];[right;left;split;[lia|exact Res]|].
 destruct (Z_lt_ge_dec (B0-Z.of_N g1) (2*thinF P)) as [D1|D1];[left;right;left;lia|].
 destruct (low_rung P L) as (w0 & (W2 & Wh) & F0 & L0).
 destruct (descendL w0 W2 ltac:(lia) ltac:(lia) (n-w0) ltac:(lia) ltac:(right;lia)) as [(w & W & E & B)|(w & W & Gd)];pose proof (lp_mono w0 w ltac:(lia)) as Mo.
 - left. right. right. exists w. split;[lia|]. split;[lia|]. split;[exact E|exact B].
 - right. right. exists w. split;[lia|]. split;[lia|]. split;[exact Gd|].
   unfold eL. pose proof (Z.div_mod (Z.of_N g1-B0) 4 ltac:(lia)) as Dz. rewrite Res in Dz.
   replace (Z.of_N g1+8*Z.of_N (LpN w)-B0) with (1+(2*((Z.of_N g1-B0)/4)+4*Z.of_N (LpN w))*2) by lia.
   rewrite Z.mod_add by lia. reflexivity.
Qed.
End Ladder.
Definition thin7 P (g1:N) : Prop :=
 let d:=needR P-Z.of_N g1 in
 Z.of_N g1<thinF P \/ (-thinF P<d<2*thinF P) \/
 exists w,thinF P<=6*Z.of_N (LpN w) /\ (w<=2*P+2)%nat /\ eW P w g1<=6*Z.of_N (LpN w)-11 /\
  (((w<=2*P+1)%nat /\ -13<eW P w g1<lowW w) \/ midW w (eW P w g1)).
Definition good7 P w g1 : Prop := goodL P (2*P+2) (needR P) g1 w.
Lemma rung7 P w g1 : (2<=w<=2*P+2)%nat -> good7 P w g1 -> eW P w g1 mod 2=1 ->
 lin3xw8_fold.kwB (2*P+2) w g1=true /\ Z.of_N (lin3xw2_fold.keE (2*P+2) w g1)=eW P w g1.
Proof.
 intros W ((E0 & E1) & Mid & _) Od. change (eL (needR P) g1 w) with (eW P w g1) in *. pose proof (LpN_eq w) as Ew. pose proof (polyL_low w) as Pl. unfold midW in Mid.
 assert (L0:0<=lowW w) by (unfold lowW;nia).
 assert (Ke:Z.of_N (lin3xw2_fold.keE (2*P+2) w g1)=eW P w g1) by (unfold lin3xw2_fold.keE,eW,needR in *;lia).
 split;[|exact Ke]. unfold lin3xw8_fold.kwB. cbv zeta.
 repeat rewrite andb_true_iff. rewrite orb_true_iff, andb_true_iff. rewrite !Nat.leb_le, !N.leb_le, N.eqb_eq.
 assert (Md:(lin3xw2_fold.keE (2*P+2) w g1 mod 2=1)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod;rewrite Ke;exact Od).
 split;[|exact Md]. split;[split;[split;[(clear - W;lia)|unfold eW,needR in *;(clear - E0 E1 Pl W;lia)]|(clear - E0 Ke Md Pl;lia)]|(clear - E0 E1 Ew Ke L0 Md Mid;lia)].
Qed.
Definition room7 P (g1:N) (r:nat) : Prop := (bnE (2*P+2)<=g1)%N /\ rN (g1-bnE (2*P+2))=r /\ thinF P<=Z.of_N (g1-bnE (2*P+2))<=64*p4 (Pnx P).
Definition rung_takes P (g1:N) : Prop := exists w,thinF P<=6*Z.of_N (LpN w) /\ lin3xw8_fold.kwB (2*P+2) w g1=true /\ (w=(2*P+2)%nat -> thinF P<=Z.of_N (lin3xw2_fold.keE (2*P+2) w g1)).
Theorem pick7 P g1 : (512<=P)%nat -> needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 ->
 ((0<Z.of_N g1)%Z -> (Z.of_N g1-needR P) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
 thin7 P g1 \/ room7 P g1 1 \/ rung_takes P g1.
Proof.
 intros L Nd Res Up. destruct (low_F P 0 ltac:(lia)) as (K & _). destruct (pickL P _ _ (needR P) g1 (ltac:(lia):(2*P+2=S (2*P+1))%nat) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(lia) Nd L Res) as [T|[(D & R)|(w & F0 & W & Gd & Od)]];[left;exact T|right;left|right;right].
 - unfold needR in *. assert (Le:(bnE (2*P+2)<=g1)%N) by lia.
   split;[exact Le|]. rewrite N2Z.inj_sub by exact Le. split;[|pose proof (N2Z.is_nonneg (bnE (2*P+2)));lia].
   apply (lin3xu3_num.rN_of _ 1 ltac:(lia)). rewrite N2Z.inj_sub by exact Le. exact R.
 - destruct (rung7 P w g1 W Gd Od) as (CB & Ke). exists w. split;[exact F0|]. split;[exact CB|]. rewrite Ke. exact (proj2 (proj2 Gd)).
Qed.
End lin3xw8b_num.

Module lin3xx1_num.
(* The thin set thin7 misses a rest with the root's 2-adic residue. Pure integers, no machine. If 2^V divides 3 g1 + 4304 u + 433 (u = 4^k, 3P = 184 u -
   40, V even, V <= 2P + 5), g1 > 0 and 2^V is above 12 thinF P + 16000 u + 5000, then no window of lin3xw8b_num.thin7 holds g1:
   (a) g1 < F: 3 g1 + 4304 u + 433 would be a nonzero multiple of 2^V below 2^V;
   (b) need - g1 near 0: 3 (need - g1) - 3200 u - 653 is a multiple of 2^V, so it is 0, but 3200 u + 653 = 1 mod 3;
   (c) the windows of e = g1 + 8 LpN w - need: 3 e - 8 4^(w+1) + 3200 u + 661 is a multiple of 2^V; it is small, so 0 or impossible by sign, and 0 is
   impossible mod 3. *)
Import Znumtheory lin3b1_jump.
Local Open Scope Z_scope.
Lemma div_small D R : 0<D -> (D|R) -> -D<R<D -> R=0.
Proof. intros P [r E] B. subst R. assert (r=0) by nia. subst. ring. Qed.
Lemma four_mod3 n : 0<=n -> exists y,4^n=3*y+1.
Proof.
 intro N. pattern n. apply natlike_ind;[exists 0;reflexivity| |exact N].
 intros m M [y E]. exists (4*y+1). rewrite Z.pow_succ_r by exact M. lia.
Qed.
(* where 4^n sits against 2^V = 4^h *)
Lemma tri h n : 0<=h -> 0<=n -> (2^(2*h) | 4^n) \/ 4*4^n=2^(2*h) \/ 16*4^n<=2^(2*h).
Proof.
 intros H N. assert (E:2^(2*h)=4^h) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite E.
 destruct (Z_le_gt_dec h n) as [L|L].
 - left. replace n with (h+(n-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl.
 - destruct (Z.eq_dec h (n+1)) as [Q|Q].
   + right;left. rewrite Q,Z.pow_add_r by lia. change (4^1) with 4. ring.
   + right;right. replace h with (n+2+(h-n-2)) by lia. rewrite !Z.pow_add_r by lia. change (4^2) with 16.
     pose proof (Z.pow_pos_nonneg 4 (h-n-2) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 n ltac:(lia) N). nia.
Qed.
Lemma lp3 n : 3*Z.of_N (LpN n)=4^Z.of_nat (S n)-1.
Proof. pose proof (lin3e35_hcr.pow4_L n). lia. Qed.
Section Thin.
Variables (P:nat) (u h g1:Z).
Hypotheses (HP:3*Z.of_nat P=184*u-40) (Hu:exists m,0<=m /\ u=3*m+1) (H0:0<=h) (HV:2*h<=2*Z.of_nat P+5)
 (Hd:(2^(2*h) | 3*g1+4304*u+433)) (Hg:0<g1)
 (Hn:lin3xw8_pick.needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)
 (Hs:12*lin3xw8b_num.thinF P+16000*u+5000<2^(2*h)).
Local Notation D := (2^(2*h)).
Local Notation F := (lin3xw8b_num.thinF P).
Local Notation R := (3*g1+4304*u+433).
Local Notation Q := (4^Z.of_nat (S (2*P+2))).
Lemma dQ : (D | Q).
Proof. rewrite Z.pow_mul_r by lia. change (2^2) with 4. replace (Z.of_nat (S (2*P+2))) with (h+(Z.of_nat (S (2*P+2))-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. Qed.
Lemma need3 : 3*lin3xw8_pick.needR P=8*Q-8-18*Z.of_nat P-12.
Proof. rewrite Hn. pose proof (lp3 (2*P+2)). lia. Qed.
Lemma win_a : ~(g1<F).
Proof. intro L. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em). pose proof (div_small D R ltac:(lia) Hd ltac:(lia)). lia. Qed.
Lemma win_b : ~(-F<lin3xw8_pick.needR P-g1<2*F).
Proof.
 intro B. pose proof need3 as N3. pose proof (lin3xw8b_num.low_F P 0 ltac:((clear - H0 HP HV Hd; lia))) as (F0 & _). destruct Hu as (m & M & Em).
 assert (Dv:(D | 8*Q-R)) by (apply Z.divide_sub_r;[apply Z.divide_mul_r,dQ|exact Hd]).
 pose proof (div_small D _ ltac:(lia) Dv ltac:(lia)). lia.
Qed.
Lemma win_c w : (w<=2*P+2)%nat ->
 ((w<=2*P+1)%nat /\ -13<lin3xw8_pick.eW P w (Z.to_N g1)<lin3xw8b_num.lowW w) \/ lin3xw8b_num.midW w (lin3xw8_pick.eW P w (Z.to_N g1)) -> False.
Proof.
 intros W Ws. pose proof need3 as N3. destruct (lin3xw8b_num.low_F P w W) as (F0 & Lw). destruct Hu as (m & M & Em).
 pose proof (lp3 w) as Lp. set (Y:=4^Z.of_nat (S w)) in *. destruct (four_mod3 (Z.of_nat (S w)) ltac:(lia)) as (y & Ey). fold Y in Ey.
 assert (Y0:0<Y) by (apply Z.pow_pos_nonneg;lia).
 assert (Ew:3*lin3xw8_pick.eW P w (Z.to_N g1)=R+8*Y-8*Q-3200*u-661) by (unfold lin3xw8_pick.eW;rewrite Z2N.id by lia;lia).
 assert (Dz:(D | 3*lin3xw8_pick.eW P w (Z.to_N g1)-8*Y+3200*u+661)).
 { replace (3*lin3xw8_pick.eW P w (Z.to_N g1)-8*Y+3200*u+661) with (R-8*Q) by lia. apply Z.divide_sub_r;[exact Hd|apply Z.divide_mul_r,dQ]. }
 set (e:=lin3xw8_pick.eW P w (Z.to_N g1)) in *. unfold lin3xw8b_num.lowW,lin3xw8b_num.midW in *. fold e in Ws.
 destruct (tri h (Z.of_nat (S w)) H0 ltac:(lia)) as [T|[T|T]];fold Y in T.
 - assert (Dy:(D | 3*e+3200*u+661)) by (replace (3*e+3200*u+661) with ((3*e-8*Y+3200*u+661)+8*Y) by ring;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,T]).
   destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dy ltac:(lia)). lia.
   + assert (Dy2:(D | 3*(e-Y+1)+3200*u+658)) by (replace (3*(e-Y+1)+3200*u+658) with ((3*e+3200*u+661)-3*Y) by ring;apply Z.divide_sub_r;[exact Dy|apply Z.divide_mul_r,T]).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + assert (Dy:(D | 3*e+3200*u+661)) by (replace (3*e+3200*u+661) with ((3*e-8*Y+3200*u+661)+2*D) by (clear - Dz Em Ew Ey Hd Hn N3 T Y e; lia);apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     pose proof (div_small D _ ltac:((clear - T Y; lia)) Dy ltac:((clear - A B HP Hs Lw e; lia))). (clear - A Dy Dz Em Ew H H0 HP Hd Hn Lp N3 T W Y e; lia).
   + assert (Dy:(D | 3*e+3200*u+661)) by (replace (3*e+3200*u+661) with ((3*e-8*Y+3200*u+661)+2*D) by lia;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     assert (Dy2:(D | 3*(e-Y+1)+3200*u+658+3*Y)) by (replace (3*(e-Y+1)+3200*u+658+3*Y) with (3*e+3200*u+661) by ring;exact Dy).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). (clear - A B Dy Dy2 Dz Em Ey F0 H HP Hd Hs Lp T W Y e; lia).
 - destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
Qed.
Theorem thin7_none : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof.
 unfold lin3xw8b_num.thin7. rewrite Z2N.id by lia. intros [A|[B|(w & _ & W & _ & Ws)]].
 - exact (win_a A).
 - exact (win_b B).
 - exact (win_c w W Ws).
Qed.
End Thin.
End lin3xx1_num.
