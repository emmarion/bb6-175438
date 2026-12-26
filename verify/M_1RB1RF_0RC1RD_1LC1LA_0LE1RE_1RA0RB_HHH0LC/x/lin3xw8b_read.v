(* lin3xw8b_read (lin3xw8b, 2026-12-25): THE NEXT PASS READS THE ROOT TAPE ON RUNG 0, WITH POLYNOMIAL FLOORS.
   read_coll7 : lin3xw8_read.read_coll (the rest does not hold the word, rung w of the KE ladder takes it) for every w with thinF P <= 6 L_w;
                e_w >= thinF P is asked only at w = 2P + 2, where 3 e + 20 is the FIRST blank of the register; on the lower rungs the marker 3 e + 20 is passed at any size.
   read_drop7 : lin3xv7_read.read_drops at p = 2P + 2 when the rest holds the word with thinF P to spare (there: 4^P).
   Over the shared base (no margin cap).  Not a statement that the machine never halts. *)
From L3 Require lin3f79_base lin3xv7_num.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3xw8_read lin3xw8b_num.
Local Open Scope nat_scope.
Local Opaque thinF.
Theorem read_coll7 x mg P m0 G g1 gf w q s : x<=1 -> 512<=P -> P mod 4=0 -> ChSz P -> rOK mg -> rOK (mg+1) -> markFit P m0 -> markFit P G -> rN G=0 ->
 (thinF P<=Z.of_N (6*LpN w))%Z -> kwB (2*P+2) w g1=true -> (w=2*P+2 -> (thinF P<=Z.of_N (keE (2*P+2) w g1))%Z) -> priceB P gf -> residueB P gf=3 ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) KV x (q+4*P+13) 3 e /\
  forall T,den (trailRuns [m0;G] (sRuns (WOv (2*P+3))++(S0,g1)::runsB P (Some gf) T)) 0inf=o (den T 0inf).
Proof.
 intros X01 L D4 Ch R0 R1 Hm Hg G0 Wh CB Eb Pb Rb Q Lim H. set (C:=Pnx P) in *. set (p:=2*P+2) in *. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (half_le P) as Hf.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=thinF P)%Z) by (intros j J;apply cost_F;lia).
 pose proof (F_half P L) as FH. destruct (low_F P 0 ltac:(lia)) as (FK & _).
 unfold markFit in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) KE x (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'. pose proof (Cost 1 ltac:(lia)) as S1'. rewrite Nat.add_1_r in S1'. destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (bank_marker (mg+1) (p4 C) KE x q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (rejoin_any (mg+1) (p4 C) x (S q) s m0 R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run x (mg+1) P [] R L (Forall_nil _) (S q) _ a ltac:(unfold C,Pnx in Q;lia) ltac:(cbn [length];lia) H1 G Hg G0 ltac:(cbn [length];lia)) as (o1 & l1 & b & Sx & H2 & D1). fold C in H2.
 cbn [length] in H2. rewrite Nat.add_0_r in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 assert (LL:limit P+1<=limit C) by (unfold limit,C,Pnx;rewrite !Nat.pow_2_r;nia).
 destruct (full_cost P gf ltac:(lia) D4 Pb Rb) as (J & W & Z0).
 pose proof (lin3w59_bridge.bnE_bneed (2*P+3) gf (bchk_fz _ _ (child_length _ Ch) ltac:(lia) J)) as Eb3. rewrite <-Eb3 in J,W,Z0.
 destruct (kwB_ok p w g1 CB) as ((Hw & Hp) & (_ & HE & _) & Eg). destruct (kwY_eq p w g1 CB) as (PY & _).
 assert (Mh:(p4 (P/2)<=p4 (2*P+3))%Z) by (apply lin3x11_debris.p4_mono;pose proof (Nat.div_mod P 2 ltac:(lia));lia).
 assert (M3:(p4 (2*P)<=p4 (2*P+3))%Z) by (apply lin3x11_debris.p4_mono;lia).
 assert (MC:(p4 (2*P+3)<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia).
 pose proof Wh as Sw. pose proof (six_half P p L ltac:(unfold p;pose proof (Nat.div_mod P 2 ltac:(lia));lia)) as Sp.
 assert (Rbig:(p4 (P/2)<=Z.of_N (keR p w g1))%Z).
 { pose proof (LpN_eq p) as Ep. pose proof (LpN_eq w) as Ew. pose proof (LpN_eq (p+1)) as Ep1.
   assert (E4:lin3k_phi.Lp (p+1)=4*lin3k_phi.Lp p+1) by (replace (p+1) with (S p) by lia;reflexivity).
   destruct (lin3xs8_ladfold.deep_L w (p-w)) as (l3 & Lw1 & Lw2). replace (w+(p-w)) with p in Lw1 by lia.
   pose proof (six_half P (p-1) L ltac:(unfold p;pose proof (Nat.div_mod P 2 ltac:(lia));lia)) as Sq. pose proof (LpN_eq (p-1)) as Eq1.
   assert (E5:lin3k_phi.Lp p=4*lin3k_phi.Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by (unfold p;lia);reflexivity).
   unfold keR. generalize dependent (keE p w g1). intros k0. intros. lia. }
 destruct (kw_word (mg+1) C p w x (S (S q)) b g1 gf X01 R1 ltac:(unfold C,Pnx;lia) ltac:(unfold p,C,Pnx;lia) ltac:(lia) ltac:(unfold p;lia) CB
   ltac:(replace (p+1) with (2*P+3) by (unfold p;lia);exact J)
   ltac:(pose proof (Cost 2 ltac:(lia));replace (S (S q)) with (q+2) by lia;unfold keZ;destruct (Nat.eqb w p) eqn:Ewp;[apply Nat.eqb_eq in Ewp;specialize (Eb Ewp);unfold keX;lia|rewrite N2Z.inj_mul in Sp|-*;lia])
   ltac:(pose proof (Cost (2+x+(p-w)) ltac:(unfold p;lia));replace (S (S q)+x+(p-w)) with (q+(2+x+(p-w))) by lia;lia)
   ltac:(pose proof (Cost (p+3) ltac:(unfold p;lia));replace (S (S q)+1+p) with (q+(p+3)) by lia;lia)
   ltac:(replace (S (S q)+2*p+4) with (q+(4*P+10)) by (unfold p;lia);pose proof (Cost (4*P+10) ltac:(lia));replace (p+1) with (2*P+3) by (unfold p;lia);unfold C;lia)
   H2) as (e & V & Me).
 do 2 eexists. exists e. split.
 - pose proof (kw_motion b p w g1 gf e V) as (SM & SO).
   refine (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) (StepX_trans _ _ _ _ _ _ _ _ Sx _)). destruct x as [|x];[exact SO|exact SM].
 - split.
   + replace (q+4*P+13) with (S (S q)+2*p+7) by (unfold p;lia). replace (p+1) with (2*P+3) in Me by (unfold p;lia). rewrite Z0 in Me. exact Me.
   + intro T. change (trailRuns [m0;G] ?Z) with ((S1,6%N)::(S0,m0)::trailRuns ([]++[G]) Z). cbn [den]. rewrite D1. rewrite sRuns_den. replace (2*P+3) with (S p) by (unfold p;lia). rewrite WOv_fzB by (unfold p;lia).
     cbn [den]. rewrite frozen_rear. unfold lin3xs8_ladfold.ladO. replace (p+1) with (2*P+3) by (unfold p;lia). reflexivity.
Qed.
Theorem read_drop7 x mg P m0 ms p G g1 r q s : x<=1 -> 512<=P -> rOK mg -> rOK (mg+1) -> Forall (markFit P) (m0::ms) -> markFit P G -> rN G=0 ->
 p=2*P+2 -> p+length (m0::ms)=2*P+3 -> room7 P g1 r -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x) (q+2*P+6+x) r e /\
  forall T,den (trailRuns ((m0::ms)++[G]) (sRuns (WOv (S p))++(S0,g1)::T)) 0inf=o (den T 0inf).
Proof.
 intros X01 L R0 R1 All Hg G0 Pe Sum (Gb & Gr & Gp) Q Lim H. rewrite <-Pe in Gb,Gr,Gp. assert (Ph:P/2<=p) by (pose proof (Nat.div_mod P 2 ltac:(lia));lia). set (C:=Pnx P) in *. cbn [length] in Sum. assert (Q0:4*P+44<=q) by (unfold C,Pnx in Q;lia).
 pose proof (big_price C ltac:(unfold C,Pnx;lia)) as X1. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
 assert (Mono:(p4 P<=p4 C)%Z) by (apply lin3x11_debris.p4_mono;unfold C,Pnx;lia). pose proof (half_le P) as Hf.
 assert (Cost:forall j,j<=4*P+13 -> (BQ (q+j)<=thinF P)%Z) by (intros j J;apply cost_F;lia).
 pose proof (F_half P L) as FH. destruct (low_F P 0 ltac:(lia)) as (FK & _).
 inversion_clear All as [|? ? Hm Rest]. unfold markFit in Hm. fold C in Hm.
 assert (Mk:exists a,vmk s m0=Some a /\ margin (mg+1) (p4 C) KE x (S q) (rN m0) a).
 { pose proof (Cost 0 ltac:(lia)) as S0'. rewrite Nat.add_0_r in S0'. pose proof (Cost 1 ltac:(lia)) as S1'. rewrite Nat.add_1_r in S1'. destruct H as [H|H].
   - pose proof (lift_any mg (p4 P) C KE x q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (bank_marker (mg+1) (p4 C) KE x q 3 s m0 R ltac:(lia) X1 ltac:(lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)).
   - pose proof (lift_any mg (p4 P) C KV x (S q) 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
     exact (rejoin_any (mg+1) (p4 C) x (S q) s m0 R X1 ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)). }
 destruct Mk as (a & E1 & H1). assert (It:vitemV s (VW (WM m0))=Some a) by exact E1.
 destruct (marks_run x (mg+1) P ms R L Rest (S q) _ a ltac:(unfold C,Pnx in Q;lia) ltac:(lia) H1 G Hg G0 ltac:(lia)) as (o1 & l1 & b & S1 & H2 & D1). fold C in H2.
 pose proof (limit_mono P C ltac:(unfold C,Pnx;lia)) as L1.
 set (u:=S (S q+length ms)) in *. assert (U:u+p=q+(2*P+4)) by (unfold u;lia).
 assert (Six:(p4 (P/2)<=Z.of_N (6*LpN p))%Z /\ (Z.of_N (6*LpN p)+40<=32*p4 C)%Z).
 { pose proof (lin3e35_hcr.pow4_L p) as E. rewrite <-p4_eq,p4S' in E. pose proof (lin3x11_debris.p4_mono p C ltac:(unfold C,Pnx;lia)) as M1. pose proof (lin3x11_debris.p4_mono (P/2) p Ph) as M2.
   pose proof (big_price p ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia)) as F. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
 pose proof (Cost (2+length ms) ltac:(lia)) as B1. replace (q+(2+length ms)) with u in B1 by (unfold u;lia).
 pose proof (Cost (2*P+4) ltac:(lia)) as B2. pose proof (Cost (2*P+5) ltac:(lia)) as B3.
 destruct (child_word x (mg+1) C p u b g1 X01 R1 ltac:(unfold C,Pnx;lia) ltac:(pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));unfold C,Pnx;lia) ltac:(unfold C,Pnx in Q;lia)
   ltac:(lia) ltac:(lia) (proj2 Six) Gb ltac:(rewrite U;lia) ltac:(replace (u+p+1) with (q+(2*P+5)) by lia;lia) H2) as (l2 & c & S4 & H3).
 rewrite Gr in H3.
 do 2 eexists. exists c. split;[exact (StepX_trans _ _ _ _ _ _ _ _ (itemX x _ _ _ It) (StepX_trans _ _ _ _ _ _ _ _ S1 S4))|].
 split;[replace (q+2*P+6+x) with (u+p+2+x) by lia;exact H3|].
 intro T. cbn [app trailRuns den]. rewrite D1,sRuns_den. rewrite WOv_fzB by (pose proof (Nat.div_mod P 2 ltac:(lia));pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia). reflexivity.
Qed.
