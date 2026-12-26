
From L3 Require lin3e304_many lin3e305_room lin3e549_bounds lin3e555_order lin3e570_ready lin3e570_row lin3ex6_open lin3ex6u_c_h42_mass lin3ex6u_c_h42_nine lin3ex6u_c_h50_bridge lin3ex6u_c_h52_entry lin3ex6u_c_h53_three lin3ex6u_c_h70_link lin3ex6u_c_i35_chain lin3ex6u_c_x03_v_i34_ten lin3ex6u_c_x12_v_h75_stop lin3ex6u_c_x12_v_h87_two lin3h68_price lin3h70_third lin3h75_stop lin3h87_two lin3x15_pay lin3x17_dig lin3x17_row lin3x21_open lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e40_l3 lin3e39_inst lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e549_weight lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3e15_ucls lin3h32_band lin3h32_line.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h41_mass lin3h32_rows lin3h36_four lin3e549_weight lin3h42_nine lin3h42_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Local Notation TBL ka := (lin3h70_third.thirdBaseL true ka).
Local Notation seedL ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation childH := lin3e581_range.childH.
Local Notation rowList := lin3e570_row.rowList.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation PL := lin3e38_lvl.PL.
From L3 Require Import lin3i40_rows.
Theorem two_rectU ka j U K : (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j ->
 (forall u, (u<=U)%nat -> RL ka (lin3e549_bounds.callDate u)) -> (K<=U)%nat ->
 priceTest lam3 (threshold ka 1) (lam3^Z.of_nat U*BL ka) K ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U K.
Proof.
 intros K9 J Cert Lim HK Pt.
 assert (K7:(7<=ka)%nat) by lia.
 assert (S2:(lin3x15_pay.anyDate ka 2)%nat) by (exact I).
 pose proof (lin3ex6u_c_x03_v_i34_ten.two_wide ka j 17 17 0 K9 J Cert) as (HD & HR & H4 & Hl & HW & Hin0 & Htest0 & Hcert).
 pose proof lin3h36_four.lam3_sixteen as L4.
 assert (Min:forall u, (u<=U)%nat -> vL lam3 (kap3K ka) (am ka u)=lam3^Z.of_nat u*BL ka).
 { intros u Hu. exact (lin3ex6u_c_h70_link.amount_price true ka u K7 S2 (Lim u Hu)). }
 pose proof (Min 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0.
 assert (Lo0:lin3e40_l3.lo3K ka<=am ka 0).
 { assert (M:massG (e2 ka) (W2 ka) (cfL (dlam (e2 ka)) 0 0) (am ka 0)).
   { unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,M0,lin3h87_two.unit_two. unfold cfL.
     change (Z.of_nat 0) with 0. change (Z.of_nat (0-0)) with 0. rewrite !Z.pow_0_r. ring. }
   destruct (Htest0 0%nat 0%nat _ ltac:(lia) ltac:(lia) ltac:(lia) M) as ((Lo & _) & _).
   rewrite lin3h87_two.e2_low in Lo. exact Lo. }
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 rewrite lin3h87_two.unit_two in HW.
 split.
 { intros u Hu. unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,(Min u Hu),lin3h87_two.unit_two. reflexivity. }
 split;[|exact Hcert].
 intros u k v Hk0 Hu Hkk M. assert (Hk:(k<=u)%nat) by lia. unfold massG in M. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,lin3h87_two.unit_two in M.
 assert (Mc:vL lam3 (kap3K ka) v=factor (upperP ka) lam2*((cfL lam3 u k*(muL lam2*lam2^2))*seedL ka)).
 { rewrite M,lin3h87_two.base_form. apply alg_u. }
 apply (lin3ex6u_c_x12_v_h87_two.two_okP ka _ v K9 (lin3x17_dig.occurs_form u k Hk0) Mc). split.
 - apply (Z.le_trans _ _ _ Lo0).
   pose proof (cf_pos lam3 u k ltac:(lia)) as Cp.
   apply (lin3h87_two.mono_vl lam3 (kap3K ka) (BL ka) _ _ 1 (cfL lam3 u k) ltac:(lia) HW Cp);[rewrite M0;symmetry;apply Z.mul_1_l|exact M].
 - pose proof (cf_rect lam3 u k U K ltac:(lia) Hk Hu Hkk HK) as Ch.
   exact (lin3h75_stop.corner_top lam3 (kap3K ka) (threshold ka 1) 0 (BL ka) v _ _ U K (lin3e40_l3.M3K ka) ltac:(lia)
     (lin3h87_two.top_threshold ka) HW HK Ch eq_refl Pt M).
Qed.
Theorem three_clockP ka w U2 K2 (U3 K3:nat) :
 (9<=ka<=ka)%nat ->
 lin3ex6_open.openReady ka ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 -> (16+4*U3<=U2)%nat -> (6+2*U3<=K2)%nat -> (K3<=U3)%nat ->
 priceTest (lamT 2) (threshold ka 2) (lamT 2^Z.of_nat U3*TBL ka) K3 ->
 rowRect (e4 ka w) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (e2 ka) (am ka 0)) U3 K3.
Proof.
 intros K Lf R2 H2 HK2 HK Pt. assert (K3':(3<=ka)%nat) by lia.
 set (G:=Z.to_N (Z.max (4096*(p4 (upstairs ka)*p4 (upstairs ka))) (B0of (upstairs ka) (dM (e2 ka))))).
 pose proof (lin3ex6u_c_h50_bridge.list_length (e2 ka) (fun u=>am ka u) 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3ex6u_c_h50_bridge.ladder_list (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 R2 4) as L.
 set (rs:=rowList (e2 ka) (am ka 0) 5) in *.
 assert (Hn:(1<=length rs /\ 3*length rs<=2*4+3)%nat) by (rewrite Len;lia).
 assert (Ri:rich (upstairs ka) G) by (unfold rich,G;lia).
 assert (G0:readyGap (e2 ka) (rs,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. change (dP (e2 ka)) with (upstairs ka). unfold G. lia. }
 assert (R3:rowRect (e4 ka w) (W4 ka (lin3h30_ladder.coefAt 4 (length rs-1))) (xinR (e2 ka) (fun u=>am ka u) 4 rs G) U3 K3).
 { apply (lin3ex6u_c_x12_v_h75_stop.three_rectP ka w _ _ U3 K3 K Lf (coef_pos _ _) (lin3x34_cap.deep_unit 4 (length rs-1) ltac:(rewrite Len;lia) ltac:(rewrite Len;lia)) HK).
   - intros m Hm.
     pose proof (lin3ex6u_c_h42_mass.massQ (e2 ka) (W2 ka) _ U2 K2 R2 m 4 rs G L Hn ltac:(lia) ltac:(rewrite Len;lia) Ri G0) as M.
     unfold upMass in M. cbn [dlam dkap dP d3K] in M.
     rewrite (lin3e41_fin.kapT_S ka 1),(lin3e41_fin.lamT_S 1).
     rewrite M. rewrite <-lam3_T. change (PL ka 2) with (upstairs ka).
     rewrite (cf_coef 4 (length rs-1) ltac:(rewrite Len;lia)). unfold W2.
     generalize (lamNext lam3^Z.of_nat m),(factor (upstairs ka) lam3),(cfL lam3 4 (length rs-1)),(factor (upperP ka) lam2),(lin3h22_values.wt 0),(seedL ka).
     intros. ring.
   - apply (Z.le_trans _ _ _ (lo4_floor ka K3')).
     apply (lin3ex6u_c_h42_nine.born_floor (e2 ka) (W2 ka) _ U2 K2 4 rs G R2);[|cbn [dlo d3K];unfold lo3K,RloG;lia|exact L|exact Hn|lia|rewrite Len;lia|exact Ri|exact G0].
     cbn [dkap d3K]. exact (lin3e305_room.kap_all ka 1 K3').
   - assert (E:vL (lamT 2) (kapT ka 2) (xinR (e2 ka) (fun u=>am ka u) 4 rs G U3)=lamT 2^Z.of_nat U3*TBL ka).
     { pose proof (lin3ex6u_c_h42_mass.massQ (e2 ka) (W2 ka) _ U2 K2 R2 U3 4 rs G L Hn ltac:(lia) ltac:(rewrite Len;lia) Ri G0) as M.
       unfold upMass in M. cbn [dlam dkap dP d3K] in M.
       rewrite <-(clock_coef ka U3).
       rewrite (lin3e41_fin.kapT_S ka 1),(lin3e41_fin.lamT_S 1).
       rewrite M. rewrite <-lam3_T. change (PL ka 2) with (upstairs ka).
       rewrite Len. change (2-1)%nat with 1%nat.
       rewrite (cf_coef 4 1 ltac:(lia)). unfold W2.
       generalize (lamNext lam3^Z.of_nat U3),(factor (upstairs ka) lam3),(cfL lam3 4 1),(factor (upperP ka) lam2),(lin3h22_values.wt 0),(seedL ka).
       intros. ring. }
     rewrite E. exact Pt. }
 rewrite Len in R3. change (2-1)%nat with 1%nat in R3.
 apply (lin3ex6u_c_h53_three.rect_ext _ _ _ _ _ _ R3).
 intros n Hn'.
 exact (lin3ex6u_c_h52_entry.xin_clock (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 R2 0%nat n G ltac:(lia) ltac:(lia)).
Qed.
