(* lin3xz6_read (stage lin3xz6): THE FRONT F1 (K1, head 0) READS THE BARE GAP OF A CARRYING ROW AND THE WORD OF THE COLLISION CELL.
     gap_read1  : one marker of residue 3; stays on F1 (from FE: lin3xy4_read.gap_read, FE);
     read_dropG : two markers and the word WOv (2P+3) whose rest holds the word behind K1 (lin3xz6_num.roomG); then K1, residue r (lin3xz1_drops.read_drops1 with thinF P for 4^(P/2));
     read_collG : the rest does not hold it, rung w of the K1 ladder takes it (lin3xw8b_k1.k1T_word); the refrozen word is behind it; exit FV.
   Every size P >= 512.  No level, no route, no test. *)
From L3 Require lin3xz6_num lin3xw8b_num lin3xw8b_k1 lin3xw8_kfold lin3xt6_core lin3xs6_z_v07_marg lin3v07_marg lin3f79_base lin3xv7_num.
From Coq Require Import List Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require lin3d25_train lin3e0_fastphi lin3e111_int lin3e35_hcr lin3x11_debris.
From L3 Require Import lin3v13_slot lin3xs6_z_v13_slot lin3e735_full lin3xs6_z_e735_full lin3v07_zero lin3xs6_z_v07_zero lin3m2_ahalf lin3e17_ret lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e77_real lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e723_intro lin3e707_cost lin3f23_bottom lin3e714_step lin3xs6_z_e714_step lin3e131_foldw lin3e136_foldv lin3e714_train lin3xs6_z_e714_train lin3e714_reserve lin3xs6_z_e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e111_marg lin3e107_cfold lin3f79_pot lin3xb8_zeron lin3ya8_z_xb8_zeron.
From L3 Require Import lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wakef lin3e107_cons.
From L3 Require Import lin3e131_tgw lin3e735_band.
From L3 Require Import lin3e707_train lin3e723_word lin3e39_sz lin3e123_tg lin3e731_render lin3e93_sweep.
From L3 Require lin3xu3_num.
Import ListNotations.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3xu3_core.
From L3 Require Import lin3ya8_z_xu3_core.
From L3 Require Import lin3xv7_read.
From L3 Require lin3w59_bridge lin3e136_gap lin3e98_frz0 lin3xs8_ladfold lin3k_phi.
From L3 Require Import lin3xw2_fold lin3xw8_fold lin3xw8_marg.
From L3 Require Import lin3h97_link lin3xs6_z_h97_link lin3i42_link lin3xs6_z_i42_link lin3i03_meter lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3xw8_read lin3xw8b_num.
Local Open Scope nat_scope.
Local Opaque thinF.
Local Notation thinF := lin3xw8b_num.thinF.
Lemma gap_read1 mg P G y s : rOK mg -> rOK (mg+1) -> 512<=P -> rN G=3 -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) y s ->
 exists o l e,StepM s o l e /\ stateG (mg+1) (Pnx P) (lin3f27_link.F1,3) (y+1) e /\ forall X,den (trailRuns [G] X) 0inf=o (den X 0inf).
Proof.
 intros R0 R1 L G3 Gb Y Lim H. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia). set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0'.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 unfold stateG in H. cbn [fst snd fK sH] in H. pose proof (lift_any mg (p4 P) Q K1 0 y 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 destruct (bank_marker (mg+1) (p4 Q) K1 0 y 3 s G R ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E & V).
 rewrite G3 in V. assert (It:vitemV s (VW (WM G))=Some a) by exact E.
 do 2 eexists. exists a. split;[exact (vitemVM_ok _ _ _ It)|]. split;[replace (y+1) with (S y) by lia;exact V|]. intro X. reflexivity.
Qed.
Lemma two_marks1 mg P m0 G q s : 512<=P -> rOK mg -> rOK (mg+1) -> markFit P m0 -> markFit P G -> rN G=0 -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 0 (S (S q)) 0 e /\ forall T,den (trailRuns [m0;G] T) 0inf=o (den T 0inf).
Proof.
 intros L R0 R1 Hm Hg G0 Q Lim H. set (C:=Pnx P) in *. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (half_le P) as Hf.
 pose proof (lin3xv7_num.cost_half P q L ltac:(lia)) as B0. pose proof (lin3xv7_num.cost_half P (S q) L ltac:(lia)) as B1.
 unfold markFit in Hm,Hg. fold C in Hm,Hg. unfold stateG in H. cbn [fst snd fK sH] in H.
 pose proof (lift_any mg (p4 P) C K1 0 q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 destruct (bank_marker (mg+1) (p4 C) K1 0 q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)) as (a & E1 & V1).
 destruct (bank_marker (mg+1) (p4 C) K1 0 (S q) _ a G R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) V1 ltac:(unfold mkGc;pose proof (BQ_ge (S q));destruct (rN m0) as [|[|[|[|[|b]]]]];pose proof (p4_nonneg (P/2));lia) ltac:(lia)) as (b & E2 & V2).
 rewrite G0 in V2. assert (I1:vitemV s (VW (WM m0))=Some a) by exact E1. assert (I2:vitemV a (VW (WM G))=Some b) by exact E2.
 do 2 eexists. exists b. split;[exact (StepM_trans _ _ _ _ _ _ _ (vitemVM_ok _ _ _ I1) (vitemVM_ok _ _ _ I2))|]. split;[exact V2|]. intro T. reflexivity.
Qed.
Theorem read_dropG mg P m0 G g1 r q s : 512<=P -> rOK mg -> rOK (mg+1) -> markFit P m0 -> markFit P G -> rN G=0 -> lin3xz6_num.roomG P g1 r ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 0 (q+2*P+6) r e /\
  forall T,den (trailRuns [m0;G] (sRuns (WOv (2*P+3))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros L R0 R1 Hm Hg G0 (Gb & Gr & Gp) Q Lim H. destruct (two_marks1 mg P m0 G q s L R0 R1 Hm Hg G0 Q Lim H) as (o1 & l1 & b & S1 & H2 & D1).
 set (C:=Pnx P) in *. set (p:=2*P+2) in *. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia). assert (H256:256<=P/2) by (apply Nat.div_le_lower_bound;lia). pose proof (Nat.Div0.mul_div_le P 2) as H2P.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=thinF P)%Z) by (intros j J;apply lin3xw8b_num.cost_F;lia). pose proof (lin3xw8b_num.F_half P L) as FH. destruct (lin3xw8b_num.low_F P 0 ltac:(lia)) as (FK & _).
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 destruct (lin3w58_band.fzcl_m4 p ltac:(unfold p;lia)) as (z & Fz & Fl). pose proof (lin3e35_kap.LpN_lin (p-1)) as D0. pose proof (lin3e35_hcr.pow4_L (p-1)) as E1.
 assert (Pw:(1000*Z.of_nat p<=4^Z.of_nat (S (p-1)))%Z).
 { replace (Z.of_nat (S (p-1))) with (8+(Z.of_nat p-8))%Z by (unfold p;lia). rewrite Z.pow_add_r by (unfold p;lia). change (4^8)%Z with 65536%Z. pose proof (Z.pow_gt_lin_r 4 (Z.of_nat p-8) ltac:(lia) ltac:(unfold p;lia)). lia. }
 assert (Bc:lin3e126_foldz.bchkG p g1=true).
 { unfold lin3e126_foldz.bchkG. rewrite (proj2 (Nat.leb_le 3 p) ltac:(unfold p;lia)),(proj2 (N.leb_le _ _) Gb). rewrite (proj2 (N.leb_le _ _)); [reflexivity|]. rewrite lin3e0_fastphi.LpF_eq. lia. }
 assert (Six:(p4 (P/2)<=Z.of_N (6*LpN (p-1)))%Z /\ (Z.of_N (6*LpN (p-1))+40<=32*p4 C)%Z).
 { rewrite <-p4_eq in E1. replace (S (p-1)) with p in E1 by (unfold p;lia). pose proof (lin3x11_debris.p4_mono p C ltac:(unfold p,C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono (P/2) p ltac:(unfold p;lia)) as M2.
   pose proof (big_price p ltac:(unfold p;lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 pose proof (Cost 2 ltac:(lia)) as B1. replace (q+2) with (S (S q)) in B1 by lia. pose proof (Cost (2+p) ltac:(unfold p;lia)) as B2. replace (q+(2+p)) with (S (S q)+p) in B2 by lia.
 destruct (lin3xs6_z_v07_marg.short_word (mg+1) C p 0 (S (S q)) 0 b g1 R1 ltac:(unfold C,Pnx;lia) ltac:(unfold p,C,Pnx;lia) ltac:(lia) ltac:(unfold p;lia) ltac:(lia) (proj2 Six) Bc ltac:(unfold C in *;lia) (or_introl eq_refl) H2) as (c & S4' & H3).
 pose proof (lin3v07_marg.short_motion _ _ _ _ S4') as S4. rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepM_trans _ _ _ _ _ _ _ S1 S4)|].
 split;[replace (q+2*P+6) with (S (S q)+p+2) by (unfold p;lia);exact H3|].
 intro T. rewrite D1,sRuns_den. replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia). reflexivity.
Qed.
Theorem read_collG mg P m0 G g1 gf w q s : 512<=P -> P mod 4=0 -> ChSz P -> rOK mg -> rOK (mg+1) -> markFit P m0 -> markFit P G -> rN G=0 ->
 (thinF P<=Z.of_N (6*LpN w))%Z -> lin3xw8_kfold.k1B (2*P+2) w g1=true -> (w=2*P+1 -> (thinF P<=Z.of_N (lin3xs8_ladfold.ladE (2*P+2) w g1))%Z) -> priceB P gf -> residueB P gf=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> stateG mg P (lin3f27_link.F1,3) q s ->
 exists o l e,StepM s o l e /\ margin (mg+1) (p4 (Pnx P)) KV 1 (q+4*P+12) 3 e /\
  forall T,den (trailRuns [m0;G] (sRuns (WOv (2*P+3))++(S0,g1)::runsB P (Some gf) T)) 0inf=o (den T 0inf).
Proof.
 intros L D4 Ch R0 R1 Hm Hg G0 Wh CB Eb Pb Rb Q Lim H. destruct (two_marks1 mg P m0 G q s L R0 R1 Hm Hg G0 Q Lim H) as (o1 & l1 & b & Sx & H2 & D1).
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
   assert (E5:lin3k_phi.Lp p=4*lin3k_phi.Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by (unfold p;lia);reflexivity).
   destruct (lin3xs8_ladfold.deep_L w (p-1-w)) as (l3 & Lw1 & Lw2). replace (w+(p-1-w)) with (p-1) in Lw1 by lia.
   unfold lin3xs8_ladfold.ladR. generalize dependent (lin3xs8_ladfold.ladE p w g1). intros k0. intros. lia. }
 destruct (lin3xw8b_k1.k1T_word (mg+1) C p w 0 (S (S q)) 0 b g1 gf ltac:(lia) R1 ltac:(unfold C,Pnx;lia) ltac:(unfold p,C,Pnx;lia) ltac:(lia) ltac:(unfold p;lia) CB
   ltac:(replace (p+1) with (2*P+3) by (unfold p;lia);exact J)
   ltac:(pose proof (Cost 2 ltac:(lia));replace (S (S q)) with (q+2) by lia;unfold lin3xw2_kfold.kN;destruct (Nat.eqb (S w) p) eqn:Ewp;[apply Nat.eqb_eq in Ewp;specialize (Eb ltac:(unfold p in Ewp;lia));unfold lin3xs8_ladfold.ladX;lia|rewrite N2Z.inj_mul in Sp|-*;lia])
   ltac:(pose proof (Cost (2+(p-w)) ltac:(unfold p;lia));replace (S (S q)+(p-w)) with (q+(2+(p-w))) by lia;lia)
   ltac:(pose proof (Cost (2+p) ltac:(unfold p;lia));replace (S (S q)+0+p) with (q+(2+p)) by lia;lia)
   ltac:(replace (S (S q)+0+2*p+3) with (q+(4*P+9)) by (unfold p;lia);pose proof (Cost (4*P+9) ltac:(lia));replace (p+1) with (2*P+3) by (unfold p;lia);unfold C;lia)
   (or_introl eq_refl) H2) as (e & V & Me).
 do 2 eexists. exists e. split;[exact (StepM_trans _ _ _ _ _ _ _ Sx (proj1 (lin3xw8b_k1.k1T_motion b p w g1 gf e V)))|]. split.
 - replace (q+4*P+12) with (S (S q)+0+2*p+6) by (unfold p;lia). replace (p+1) with (2*P+3) in Me by (unfold p;lia). rewrite Z0 in Me. replace (S (S q)+0+2*p+6) with (S (S q)+0+2*p+6) by lia. exact Me.
 - intro T. rewrite D1. rewrite sRuns_den. replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia).
   cbn [den]. rewrite frozen_rear. unfold lin3xs8_ladfold.ladO. replace (p+1) with (2*P+3) by (unfold p;lia). reflexivity.
Qed.
