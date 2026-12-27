(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62.
From Coq Require Znumtheory.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e126_to_e402_gate
 e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e202_to_i05_turn e26_to_e485_digits e39_to_e365_tight e448_to_f23_slots e51_to_e111_item
 e51_to_e93_frz e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e734_to_x03_tape e735_band_to_full e741_to_v11_wordall e77_to_perf_ta
 e84_to_e714_step e93_to_e612_life ex6u_to_xw8_marg f14_to_v07_marg f14_to_v16_word f17_to_h93_rows i03_to_v13_slot m1_to_m2_reent v07_to_xb8_zeron
 v07_to_xs8_lad v08_to_xs8_ladmarg v16_to_xt6_lser w58_to_xs8_ladfold x11_to_xx1_num x48_to_xw8b_two xd0_to_zg_restnum xs8_to_xx5_walk
 xv7_to_ya4_miss1 xv7_to_ya6_class xw2_to_xw2_room xy4_adic_to_rest xz1_to_zg_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xz6_num.
(* The K1 ladder at the collision cell.
     A row entered on the front F1 reads its word behind K1, which needs needG P = 8 L_(2P+1) - 6P - 4 (behind KE: needR P = 8 L_(2P+2) - 6P - 4); the rungs are w <= 2P + 1.
     need_G     : needG from needR;   pickG : thinG, or the rest holds the word with thinF P to spare, or some rung of the K1 ladder takes it;
     thinG_none : thinG holds no rest g1 with 2^(2h) | 3 g1 + Kc, Kc = 18 P + 21 modulo 3 (lin3xy4_rest.thin7_none, the same argument).  Row-free: P alone. *)
Import List lin3b1_jump lin3s7_blk lin3e93_sweep lin3e105_skel lin3v07_zero lin3e20_zone lin3xw8_pick lin3xw8b_num Znumtheory.
Local Open Scope Z_scope.
Local Opaque p4.
Definition needG P : Z := Z.of_N (lin3e126_foldz.bneedG (2*P+2)).
Definition eG P w g1 : Z := Z.of_N g1+8*Z.of_N (LpN w)-needG P.
Lemma need_G P : (512<=P)%nat -> needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 -> needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4.
Proof.
 intros L N. unfold needG. unfold needR in N. set (p:=(2*P+2)%nat) in *. pose proof (lin3e98_frz0.frz_room0 p) as F0. rewrite <-lin3e51_wakef.fzcl_eq in F0.
 assert (EN:Z.of_N (bnE p)=(8*Z.of_N (LpN p)+4*Z.of_nat p+12-Z.of_nat (lin3e51_wakef.fzcl p))%Z) by (unfold bnE;rewrite lin3b1_jump.LpN_eq;lia).
 assert (EG:Z.of_N (lin3e126_foldz.bneedG p)=(8*Z.of_N (LpN (p-1))+4*Z.of_nat p+12-Z.of_nat (lin3e51_wakef.fzcl p))%Z).
 { destruct (lin3w58_band.fzcl_m4 p ltac:(unfold p;lia)) as (z & Fz & Fl). pose proof (lin3e35_kap.LpN_lin (p-1)) as D1. pose proof (lin3e35_hcr.pow4_L (p-1)) as E1.
   assert (Pw:(1000*Z.of_nat p<=4^Z.of_nat (S (p-1)))%Z).
   { replace (Z.of_nat (S (p-1))) with (8+(Z.of_nat p-8))%Z by (unfold p;lia). rewrite Z.pow_add_r by (unfold p;lia). change (4^8)%Z with 65536%Z. pose proof (Z.pow_gt_lin_r 4 (Z.of_nat p-8) ltac:(clear;lia) ltac:(unfold p;(clear - EN Fz L N p;lia))). lia. }
   unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq. lia. }
 replace (p-1)%nat with (2*P+1)%nat in EG by (unfold p;lia). lia.
Qed.
Definition thinG P (g1:N) : Prop :=
 let d:=needG P-Z.of_N g1 in
 Z.of_N g1<thinF P \/ (-thinF P<d<2*thinF P) \/
 exists w,thinF P<=6*Z.of_N (LpN w) /\ (w<=2*P+1)%nat /\ eG P w g1<=6*Z.of_N (LpN w)-11 /\
  (((w<=2*P)%nat /\ -13<eG P w g1<lowW w) \/ midW w (eG P w g1)).
Definition goodG P w g1 : Prop := goodL P (2*P+1) (needG P) g1 w.
Lemma rungG P w g1 : (2<=w<=2*P+1)%nat -> goodG P w g1 -> eG P w g1 mod 2=1 ->
 lin3xw8_kfold.k1B (2*P+2) w g1=true /\ Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1)=eG P w g1.
Proof.
 intros W ((E0 & E1) & Mid & _) Od. change (eL (needG P) g1 w) with (eG P w g1) in *. pose proof (LpN_eq w) as Ew. pose proof (polyL_low w) as Pl. unfold midW in Mid.
 assert (L0:0<=lowW w) by (unfold lowW;nia).
 assert (Ke:Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1)=eG P w g1) by (unfold lin3xs8_ladfold.ladE,eG,needG in *;lia).
 split;[|exact Ke]. unfold lin3xw8_kfold.k1B. cbv zeta.
 repeat rewrite andb_true_iff. rewrite orb_true_iff, andb_true_iff. rewrite !Nat.leb_le, !N.leb_le, N.eqb_eq.
 assert (Md:(lin3xs8_ladfold.ladE (2*P+2) w g1 mod 2=1)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod;rewrite Ke;exact Od).
 split;[|exact Md]. split;[split;[split;[(clear - W;lia)|unfold eG,needG in *;(clear - E0 E1 Pl W;lia)]|(clear - E0 Ke Md Pl;lia)]|(clear - E0 E1 Ew Ke L0 Md Mid;lia)].
Qed.
Definition roomG P (g1:N) (r:nat) : Prop := (lin3e126_foldz.bneedG (2*P+2)<=g1)%N /\ rN (g1-lin3e126_foldz.bneedG (2*P+2))=r /\ thinF P<=Z.of_N (g1-lin3e126_foldz.bneedG (2*P+2))<=64*p4 (Pnx P).
Definition rungG_takes P (g1:N) : Prop := exists w,thinF P<=6*Z.of_N (LpN w) /\ lin3xw8_kfold.k1B (2*P+2) w g1=true /\ (w=(2*P+1)%nat -> thinF P<=Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1)).
Theorem pickG P g1 : (512<=P)%nat -> needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4 ->
 ((0<Z.of_N g1)%Z -> (Z.of_N g1-needG P) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
 thinG P g1 \/ roomG P g1 1 \/ rungG_takes P g1.
Proof.
 intros L Nd Res Up. destruct (low_F P 0 ltac:(lia)) as (K & _). destruct (pickL P _ _ (needG P) g1 (ltac:(lia):(2*P+1=S (2*P))%nat) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));lia) ltac:(lia) Nd L Res) as [T|[(D & R)|(w & F0 & W & Gd & Od)]];[left;exact T|right;left|right;right].
 - unfold needG in *. assert (Le:(lin3e126_foldz.bneedG (2*P+2)<=g1)%N) by lia.
   split;[exact Le|]. rewrite N2Z.inj_sub by exact Le. split;[|pose proof (N2Z.is_nonneg (lin3e126_foldz.bneedG (2*P+2)));lia].
   apply (lin3xu3_num.rN_of _ 1 ltac:(lia)). rewrite N2Z.inj_sub by exact Le. exact R.
 - destruct (rungG P w g1 W Gd Od) as (CB & Ke). exists w. split;[exact F0|]. split;[exact CB|]. rewrite Ke. exact (proj2 (proj2 Gd)).
Qed.
Theorem thinG_none P Kc h g1 : 0<Kc -> (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) -> 0<=h -> 2*h<=2*Z.of_nat P+5 -> (2^(2*h) | 3*g1+Kc) -> 0<g1 ->
 needG P=8*Z.of_N (LpN (2*P+1))-6*Z.of_nat P-4 -> 12*thinF P+4*Kc+5000<2^(2*h) -> ~thinG P (Z.to_N g1).
Proof. intros K0 Hu H0 HV Hd Hg Hn Hs. exact (lin3xy4_rest.thinL_none P (2*P+1) (2*P) Kc h g1 (needG P) ltac:(clear - Hd;lia) K0 Hu H0 ltac:(clear - HV Hd;lia) Hd Hg Hn Hs). Qed.
End lin3xz6_num.

Module lin3xz6_read.
(* The front F1 (K1), either register x0 (lin3xz1_drops.at0: 0 the child, 1 the others), reads the bare gap of a carrying row and the word of the collision cell.
     gap_read1  : one marker of residue 3; stays on F1 (from FE: lin3xy4_read.gap_read, FE);
     read_dropG : two markers and the word WOv (2P+3) whose rest holds the word behind K1 (lin3xz6_num.roomG); then K1, residue r (lin3xz1_drops.read_drops1 with thinF P for 4^(P/2));
     read_collG : the rest does not hold it, rung w of the K1 ladder takes it (lin3xw8b_k1.k1T_word); the refrozen word is behind it; exit FV.
   Every size P >= 512. *)
Import lin3v13_slot lin3e735_full lin3v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3e77_real lin3e105_skel lin3f10_guard lin3f23_read
 lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3e714_reserve lin3b2_rle lin3e20_zone
 lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons lin3e131_tgw lin3e735_band
 lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3xu3_core lin3xv7_read lin3xw2_fold lin3xw8_fold lin3xw8_marg lin3h97_link
 lin3i42_link lin3i03_meter lin3e93_sweep lin3xw8_read lin3xw8b_num.
Local Notation thinF := lin3xw8b_num.thinF.
Local Opaque p4 BQ thinF.
Lemma gap_read1 x0 mg P G y s : rOK mg -> rOK (mg+1) -> 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) y 3 s ->
 exists o l e,StepX x0 s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (y+1) 3 e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros R0 R1 L G3 Gb Y Lim H. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;(clear - R1;lia)). set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0'.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 pose proof (lift_any mg (p4 P) Q K1 (1-x0) y 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 destruct (bank_marker (mg+1) (p4 Q) K1 (1-x0) y 3 s G R ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
 rewrite G3 in V. assert (It:vitemV s (VW (WM G))=Some a) by exact E.
 do 2 eexists. exists a. split;[exact (itemX x0 _ _ _ It)|]. split;[replace (y+1) with (S y) by lia;exact V|]. intro X. reflexivity.
Qed.
Lemma two_marks1 x0 mg P m0 G q s : 512<=P -> rOK mg -> rOK (mg+1) -> markFit P m0 -> markFit P G -> rN G=0 -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepX x0 s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (S (S q)) 0 e /\ forall T,den (trailRuns [m0;G] T) 0inf=o (den T 0inf).
Proof.
 intros L R0 R1 Hm Hg G0 Q Lim H. set (C:=Pnx P) in *. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (half_le P) as Hf.
 pose proof (lin3xv7_num.cost_half P q L ltac:(lia)) as B0. pose proof (lin3xv7_num.cost_half P (S q) L ltac:(lia)) as B1.
 unfold markFit in Hm,Hg. fold C in Hm,Hg.
 pose proof (lift_any mg (p4 P) C K1 (1-x0) q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 destruct (bank_marker (mg+1) (p4 C) K1 (1-x0) q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E1 & V1).
 destruct (bank_marker (mg+1) (p4 C) K1 (1-x0) (S q) _ a G R ltac:((clear - B1 C Hf Mono; lia)) X1 ltac:((clear - L Q0; lia)) ltac:(discriminate) V1 ltac:(unfold mkGc;pose proof (BQ_ge (S q));destruct (rN m0) as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));(first [clear - B1 C H0 Hg L; lia | clear - C L; lia | clear - B1 C Hg L; lia | lia])) ltac:((clear - C Hg; lia))) as (b & E2 & V2).
 rewrite G0 in V2. assert (I1:vitemV s (VW (WM m0))=Some a) by exact E1. assert (I2:vitemV a (VW (WM G))=Some b) by exact E2.
 do 2 eexists. exists b. split;[exact (StepX_trans x0 _ _ _ _ _ _ _ (itemX x0 _ _ _ I1) (itemX x0 _ _ _ I2))|]. split;[exact V2|]. intro T. reflexivity.
Qed.
Theorem read_dropG x0 mg P m0 G g1 r q s : 512<=P -> rOK mg -> rOK (mg+1) -> markFit P m0 -> markFit P G -> rN G=0 -> lin3xz6_num.roomG P g1 r ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepX x0 s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (q+2*P+6) r e /\
  forall T,den (trailRuns [m0;G] (sRuns (WOv (2*P+3))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros L R0 R1 Hm Hg G0 (Gb & Gr & Gp) Q Lim H. destruct (two_marks1 x0 mg P m0 G q s L R0 R1 Hm Hg G0 Q Lim H) as (o1 & l1 & b & S1 & H2 & D1).
 set (C:=Pnx P) in *. set (p:=2*P+2) in *. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;(clear - Q;lia)). assert (H256:256<=P/2) by (apply Nat.div_le_lower_bound;lia). pose proof (Nat.Div0.mul_div_le P 2) as H2P.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=thinF P)%Z) by (intros j J;apply lin3xw8b_num.cost_F;lia). pose proof (lin3xw8b_num.F_half P L) as FH. destruct (lin3xw8b_num.low_F P 0 ltac:(clear - L;lia)) as (FK & _).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 destruct (lin3w58_band.fzcl_m4 p ltac:(unfold p;lia)) as (z & Fz & Fl). pose proof (lin3e35_kap.LpN_lin (p-1)) as D0. pose proof (lin3e35_hcr.pow4_L (p-1)) as E1.
 assert (Pw:(1000*Z.of_nat p<=4^Z.of_nat (S (p-1)))%Z).
 { replace (Z.of_nat (S (p-1))) with (8+(Z.of_nat p-8))%Z by (unfold p;(clear - C FK Gp L p;lia)). rewrite Z.pow_add_r by (unfold p;lia). change (4^8)%Z with 65536%Z. pose proof (Z.pow_gt_lin_r 4 (Z.of_nat p-8) ltac:(lia) ltac:(unfold p;lia)). (clear - C FK Gp H0 L p; lia). }
 assert (Bc:lin3e126_foldz.bchkG p g1=true).
 { unfold lin3e126_foldz.bchkG. rewrite (proj2 (Nat.leb_le 3 p) ltac:(unfold p;(clear - C FK Gp L p;lia))),(proj2 (N.leb_le _ _) Gb). rewrite (proj2 (N.leb_le _ _)); [reflexivity|]. rewrite lin3e0_fastphi.LpF_eq. clear - E1 Fl Fz L Pw p;lia. }
 assert (Six:(p4 (P/2)<=Z.of_N (6*LpN (p-1)))%Z /\ (Z.of_N (6*LpN (p-1))+40<=32*p4 C)%Z).
 { rewrite <-p4_eq in E1. replace (S (p-1)) with p in E1 by (unfold p;lia). pose proof (lin3x11_debris.p4_mono p C ltac:(unfold p,C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono (P/2) p ltac:(unfold p;(clear - C FK Gp H2P L p;lia))) as M2.
   pose proof (big_price p ltac:(unfold p;lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. clear - C E1 FH FK M1 M2 p;lia. }
 pose proof (Cost 2 ltac:(lia)) as B1. replace (q+2) with (S (S q)) in B1 by (clear;lia). pose proof (Cost (2+p) ltac:(unfold p;lia)) as B2. replace (q+(2+p)) with (S (S q)+p) in B2 by lia.
 destruct (lin3v07_marg.short_word (mg+1) C p (1-x0) (S (S q)) 0 b g1 R1 ltac:(unfold C,Pnx;(clear - C FK Gp L p; lia)) ltac:(unfold p,C,Pnx;(clear - C FK Gp L p; lia)) ltac:((clear - C FK Gp L Q0 p; lia)) ltac:(unfold p;(clear - C FK Gp L L1 Lim p; lia)) ltac:((clear - B1 C E1 FH L Pw Six p; lia)) (proj2 Six) Bc ltac:(unfold C in *;(clear - B2 FK Gp L p; lia)) (or_introl eq_refl) H2) as (c & S4' & H3).
 pose proof (lin3xz1_drops.shortX x0 _ _ _ _ S4') as S4. rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans x0 _ _ _ _ _ _ _ S1 S4)|].
 split;[replace (q+2*P+6) with (S (S q)+p+2) by (unfold p;(clear;lia));exact H3|].
 intro T. rewrite D1,sRuns_den. replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;(clear - C FK Gp L p;lia)). reflexivity.
Qed.
Theorem read_collG x0 mg P m0 G g1 gf w q s : 512<=P -> P mod 4=0 -> ChSz P -> rOK mg -> rOK (mg+1) -> markFit P m0 -> markFit P G -> rN G=0 ->
 (thinF P<=Z.of_N (6*LpN w))%Z -> lin3xw8_kfold.k1B (2*P+2) w g1=true -> (w=2*P+1 -> (thinF P<=Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1))%Z) -> priceB P gf -> residueB P gf=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> margin mg (p4 P) K1 (1-x0) q 3 s ->
 exists o l e,StepX x0 s o l e /\ margin (mg+1) (p4 (Pnx P)) KV (1-(1-x0)) (q+4*P+12+(1-x0)) 3 e /\
  forall T,den (trailRuns [m0;G] (sRuns (WOv (2*P+3))++(S0,g1)::runsB P (Some gf) T)) 0inf=o (den T 0inf).
Proof.
 intros L D4 Ch R0 R1 Hm Hg G0 Wh CB Eb Pb Rb Q Lim H. destruct (two_marks1 x0 mg P m0 G q s L R0 R1 Hm Hg G0 Q Lim H) as (o1 & l1 & b & Sx & H2 & D1).
 set (C:=Pnx P) in *. set (p:=2*P+2) in *. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia). assert (H256:256<=P/2) by (apply Nat.div_le_lower_bound;lia). pose proof (Nat.Div0.mul_div_le P 2) as H2P.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=thinF P)%Z) by (intros j J;apply lin3xw8b_num.cost_F;lia). pose proof (lin3xw8b_num.F_half P L) as FH. destruct (lin3xw8b_num.low_F P 0 ltac:(lia)) as (FK & _).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1. assert (LL:limit P+1<=limit C) by (unfold limit,C,Pnx;rewrite !Nat.pow_2_r;nia).
 destruct (full_cost P gf ltac:(lia) D4 Pb Rb) as (J & W & Z0).
 pose proof (lin3w59_bridge.bnE_bneed (2*P+3) gf (bchk_fz _ _ (child_length _ Ch) ltac:(lia) J)) as Eb3. rewrite <-Eb3 in J,W,Z0.
 destruct (lin3xw8_kfold.k1B_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & Eg).
 assert (M3:(p4 (P/2)<=p4 (2*P+3))%Z) by (apply lin3x11_debris.p4_mono;lia).
 assert (MC:(p4 (2*P+3)<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia).
 pose proof (lin3xw8_read.six_half P (p-1) L ltac:(unfold p;lia)) as Sp.
 assert (Rbig:(p4 (P/2)<=Z.of_N (lin3xs8_ladfold.ladR p w g1))%Z).
 { pose proof (LpN_eq p) as Ep. pose proof (LpN_eq w) as Ew. pose proof (LpN_eq (p+1)) as Ep1. pose proof (LpN_eq (p-1)) as Eq1.
   assert (E4:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   assert (E5:lin3k_phi.Lp p=4*lin3k_phi.Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by (unfold p;(clear - FH FK Hp L M3 W p;lia));reflexivity).
   destruct (lin3xs8_ladfold.deep_L w (p-1-w)) as (l3 & Lw1 & Lw2). replace (w+(p-1-w)) with (p-1) in Lw1 by (clear - FH FK Hp L M3 W p; lia).
   unfold lin3xs8_ladfold.ladR. generalize dependent (lin3xs8_ladfold.ladE p w g1). intros k0. intros. (clear - E4 E5 Ep1 Eq1 Ew FH FK HE Lw1 Lw2 M3 Sp W p; lia). }
 destruct (lin3xw8b_k1.k1T_word (mg+1) C p w (1-x0) (S (S q)) 0 b g1 gf (Nat.le_sub_l 1 x0) R1 ltac:(unfold C,Pnx;(clear - FH FK L M3 W; lia)) ltac:(unfold p,C,Pnx;(clear - FH FK L M3 W; lia)) ltac:((clear - FH FK L M3 Q0 W; lia)) ltac:(unfold p;(clear - C FH FK Hp LL Lim M3 W p; lia)) CB
   ltac:(replace (p+1) with (2*P+3) by (unfold p;(clear; lia));exact J)
   ltac:(pose proof (Cost 2 ltac:((clear - FH FK L M3 W; lia)));replace (S (S q)) with (q+2) by (clear; lia);unfold lin3xw2_kfold.kN;destruct (Nat.eqb (S w) p) eqn:Ewp;[apply Nat.eqb_eq in Ewp;specialize (Eb ltac:(unfold p in Ewp;(clear - Ewp FH FK M3 W; lia)));unfold lin3xs8_ladfold.ladX;(clear - Eb FH FK H0 M3 W p; lia)|rewrite N2Z.inj_mul in Sp|-*;(clear - FH FK H0 M3 Sp W p; lia)])
   ltac:(pose proof (Cost (2+(p-w)) ltac:(unfold p;(clear - FH FK Hw L M3 W; lia)));replace (S (S q)+(p-w)) with (q+(2+(p-w))) by (clear - p; lia);(clear - FH FK H0 Hp M3 W Wh p; lia))
   ltac:(pose proof (Cost (2+(1-x0)+p) ltac:(unfold p;(clear - FH FK L M3 W; lia)));replace (S (S q)+(1-x0)+p) with (q+(2+(1-x0)+p)) by (clear - p; lia);(clear - FH FK H0 M3 Rbig W p; lia))
   ltac:(replace (S (S q)+(1-x0)+2*p+3) with (q+(4*P+9+(1-x0))) by (unfold p;(clear; lia));pose proof (Cost (4*P+9+(1-x0)) ltac:((clear; lia)));replace (p+1) with (2*P+3) by (unfold p;(clear; lia));unfold C;(clear - FH FK H0 M3 W; lia))
   (or_introl eq_refl) H2) as (e & V & Me).
 do 2 eexists. exists e. split;[exact (StepX_trans x0 _ _ _ _ _ _ _ Sx (match x0 as z return StepX z _ _ _ _ with 0 => proj2 (lin3xw8b_k1.k1T_motion b p w g1 gf e V) | _ => proj1 (lin3xw8b_k1.k1T_motion b p w g1 gf e V) end))|]. split.
 - replace (q+4*P+12+(1-x0)) with (S (S q)+(1-x0)+2*p+6) by (unfold p;lia). replace (p+1) with (2*P+3) in Me by (unfold p;lia). rewrite Z0 in Me. exact Me.
 - intro T. rewrite D1. rewrite sRuns_den. replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia).
   cbn [den]. rewrite frozen_rear. unfold lin3xs8_ladfold.ladO. replace (p+1) with (2*P+3) by (unfold p;lia). reflexivity.
Qed.
End lin3xz6_read.
