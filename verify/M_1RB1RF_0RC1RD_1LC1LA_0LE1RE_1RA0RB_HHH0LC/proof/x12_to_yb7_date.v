(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e246_to_h10_exit
 e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e267_to_e581_range e272_to_h69_last e27_to_e38_up e290_to_e549_weight e305_to_e311_small
 e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e415_to_h63_point e445_to_i49_final
 e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e547_to_h17_limit e565_to_exv_law e585_to_e684_depth e645_to_x17_dig e649_to_ya6_rows
 e697_to_h22_four e774_to_xf2_cut e83_to_e89_tokj ex6u_c_i35_to_x03_v_i35_chain ex6u_to_i31_tower ex6u_to_xt1_lroot ex6u_to_xt1_lscan exv_to_exv_rows
 exv_to_xy0_read exv_to_yb1_paid h17_to_h17_e595_range h20_to_h30_restart h32_to_x21_row h68_to_x12_v_i40_rows xs7_to_xw4_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation dt := lin3ex6u_y01h_rows.dt.

Module lin3x12_tower.
Import Znumtheory Zpow_facts lin3e41_tow lin3h30_ladder lin3e39_inst lin3e9_inv lin3h22_values lin3e41_fin lin3e302_pure lin3h32_band lin3h32_line
 lin3e581_range lin3e270_range lin3h36_four lin3h51_adm lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Section Tower.
Variables (Uf Kf:nat->nat).
Definition fits (j:nat) : Prop :=
 (Kf j<=Uf j)%nat /\ (Kf (S j)<=Uf (S j))%nat /\ (16<=Uf j)%nat /\ (12+4*Uf (S j)<=Uf j)%nat /\ (6+2*Uf (S j)<=Kf j)%nat.
End Tower.
End lin3x12_tower.

Module lin3xg2_three.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e40_l3 lin3e39_inst
 lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e549_weight
 lin3e41_fin.
Local Open Scope nat_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3e15_ucls lin3h32_band lin3h32_line lin3e581_range lin3e267_class lin3e270_range lin3h41_mass lin3h32_rows lin3h36_four
 lin3h42_nine lin3h42_four.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation TBL ka := (lin3h70_third.thirdBaseL true ka).
Local Notation seedL ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Import lin3i40_rows.
Local Notation rowList := lin3e570_row.rowList.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation PL := lin3e38_lvl.PL.
Theorem three_clock12 ka w U2 K2 (U3 K3:nat) :
 (9<=ka)%nat ->
 lin3ex6_open.openReady ka ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 -> (16<=U2)%nat -> (12+4*U3<=U2)%nat -> (6+2*U3<=K2)%nat -> (K3<=U3)%nat ->
 priceTest (lamT 2) (threshold ka 2) (lamT 2^Z.of_nat U3*TBL ka) K3 ->
 rowRect (e4 ka w) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (e2 ka) (am ka 0)) U3 K3.
Proof.
 intros K Lf R2 H16 H2 HK2 HK Pt. assert (K3':(3<=ka)%nat) by lia.
 set (G:=Z.to_N (Z.max (4096*(p4 (upstairs ka)*p4 (upstairs ka))) (B0of (upstairs ka) (dM (e2 ka))))).
 pose proof (lin3ex6u_c_h50_bridge.list_length (e2 ka) (fun u=>am ka u) 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3ex6u_c_h50_bridge.ladder_list (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 R2 4) as L.
 set (rs:=rowList (e2 ka) (am ka 0) 5) in *.
 assert (Hn:(1<=length rs /\ 3*length rs<=2*4+3)%nat) by (rewrite Len;lia).
 assert (Ri:rich (upstairs ka) G) by (unfold rich,G;lia).
 assert (G0:readyGap (e2 ka) (rs,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. change (dP (e2 ka)) with (upstairs ka). unfold G. lia. }
 assert (R3:rowRect (e4 ka w) (W4 ka (lin3h30_ladder.coefAt 4 (length rs-1))) (xinR (e2 ka) (fun u=>am ka u) 4 rs G) U3 K3).
 { apply (lin3x12_v_h75_stop.three_rectP ka w _ _ U3 K3 K Lf (coef_pos _ _) (lin3x34_cap.deep_unit 4 (length rs-1) ltac:(rewrite Len;lia) ltac:(rewrite Len;lia)) HK).
   - intros m Hm.
     pose proof (lin3h42_mass.massQ (e2 ka) (W2 ka) _ U2 K2 R2 m 4 rs G L Hn ltac:(clear - H2 Hm;lia) ltac:(rewrite Len;(clear - HK2 Hm;lia)) Ri G0) as M.
     unfold upMass in M. cbn [dlam dkap dP d3K] in M.
     rewrite (lin3e41_fin.kapT_S ka 1),(lin3e41_fin.lamT_S 1).
     rewrite M. rewrite <-lam3_T. change (PL ka 2) with (upstairs ka).
     rewrite (cf_coef 4 (length rs-1) ltac:(rewrite Len;lia)). unfold W2.
     generalize (lamNext lam3^Z.of_nat m),(factor (upstairs ka) lam3),(cfL lam3 4 (length rs-1)),(factor (upperP ka) lam2),(lin3h22_values.wt 0),(seedL ka).
     intros. ring.
   - apply (Z.le_trans _ _ _ (lo4_floor ka K3')).
     apply (lin3h42_nine.born_floor (e2 ka) (W2 ka) _ U2 K2 4 rs G R2);[|cbn [dlo d3K];unfold lo3K,RloG;(clear;lia)|exact L|exact Hn|(clear - H16;lia)|rewrite Len;(clear - HK HK2;lia)|exact Ri|exact G0].
     cbn [dkap d3K]. exact (lin3e305_room.kap_all ka 1 K3').
   - assert (E:vL (lamT 2) (kapT ka 2) (xinR (e2 ka) (fun u=>am ka u) 4 rs G U3)=lamT 2^Z.of_nat U3*TBL ka).
     { pose proof (lin3h42_mass.massQ (e2 ka) (W2 ka) _ U2 K2 R2 U3 4 rs G L Hn ltac:(lia) ltac:(rewrite Len;lia) Ri G0) as M.
       unfold upMass in M. cbn [dlam dkap dP d3K] in M.
       rewrite <-(clock_coef ka U3).
       rewrite (lin3e41_fin.kapT_S ka 1),(lin3e41_fin.lamT_S 1).
       rewrite M. rewrite <-lam3_T. change (PL ka 2) with (upstairs ka).
       rewrite Len. change (2-1)%nat with 1%nat.
       rewrite (cf_coef 4 1 ltac:(clear;lia)). unfold W2.
       generalize (lamNext lam3^Z.of_nat U3),(factor (upstairs ka) lam3),(cfL lam3 4 1),(factor (upperP ka) lam2),(lin3h22_values.wt 0),(seedL ka).
       intros. ring. }
     rewrite E. exact Pt. }
 rewrite Len in R3. change (2-1)%nat with 1%nat in R3.
 assert (Ch:lin3e41_tow.ChD (e2 ka) (e4 ka w)) by exact (lin3e41_fin.ch34_K ka 17 17 0 (ka+9) (S (ka+9)) w ltac:(lia)).
 apply (lin3ex6u_c_i27_rect.rect_clock (e2 ka) (e4 ka w) _ _ (am ka 0) U3 K3 Ch R3).
 exact (lin3h52_entry.xin_clock (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 R2 0%nat 0%nat G ltac:(lia) ltac:(lia)).
Qed.
End lin3xg2_three.

Module lin3xk4_tight.
(* The rectangle of row four and of every row above it, from the row's price threshold (as for row three). The top end of the window is what the
   threshold says, the low end is the row's start value. *)
(* The lower end of the window of a row above row three lies under its start value. *)
Import Znumtheory Zpow_facts lin3e38_k2 lin3e35_kap lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e34_tr
 lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e41_fin lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls
 lin3e39_ncfz lin3h32_line lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_mass lin3h36_four lin3h41_four lin3h42_nine lin3h51_adm.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation PL := lin3e38_lvl.PL.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation factor := lin3e302_pure.factor.
Local Notation childH := lin3e581_range.childH.
Local Notation ucb3 := lin3e39_ncfz.ucb3.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation vL := lin3e27_geo.vL.
Local Opaque kap2K lam3 kap3K kapT lamT.
Lemma low_end ka i : (3<=ka)%nat -> Z.of_N (lin3e15_ucls.RloG ucb3 (PL ka (S (S (S i)))))<=4^Z.of_nat (PL ka (S (S i))).
Proof.
 intro K3. pose proof (regA_PL ka (S (S i)) K3) as R. change (PL ka (S (S (S i)))) with (lin3e20_zone.Pnx (PL ka (S (S i)))).
 destruct R as ((Bd & _) & _). generalize dependent (PL ka (S (S i))). intros P Bd.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)) as PL4. unfold lin3e15_ucls.RloG,lin3e20_zone.Pnx. change (lin3e15_ucls.ub ucb3) with 3%N. clear - Bd PL4. lia.
Qed.
(* Both ends of the window from the mass: v0 = the row's start value, c1 >= 1; the top end is the price threshold. *)
Lemma window (l kp lo M4 W v v0 c1:Z) (U K:nat) : 4<=l -> 0<=W -> (K<=U)%nat -> 1<=c1<=cfL l U K ->
 vL l kp v0=W -> vL l kp v=c1*W -> lo<=v0 -> priceTest l (vL l kp (M4+1)) (l^Z.of_nat U*W) K -> lo<=v<=M4.
Proof.
 intros L W0 KU C1 M0 M Lo Pt. split.
 - assert (A:vL l kp v0<=vL l kp v) by (rewrite M0,M;clear - W0 C1;nia). unfold vL in A.
   assert (B:v0<=v) by (apply (Z.mul_le_mono_pos_l _ _ (l-1));clear - A L;lia). clear - B Lo. lia.
 - exact (lin3h75_stop.corner_top l kp _ W W v c1 _ U K M4 ltac:(clear - L;lia) eq_refl W0 KU (proj2 C1) eq_refl Pt M).
Qed.
Theorem next_tight0 ka i cl h kc jc kk a b w W x U K u rs G U1 K1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l u (length rs-1)*W) in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> rowRect e W x U K -> (K<=U)%nat ->
 (K1<=U1)%nat -> priceTest (dlam e1) (threshold ka (S (S i))) (dlam e1^Z.of_nat U1*W1) K1 ->
 lin3ex6_wave.carried ka (S i) W1 ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*U1+8<=U)%nat -> (length rs+2*U1+4<=K)%nat -> rich P G ->
 readyGap e (rs,G,None,None) ->
 rowRect e1 W1 (xinR e x u rs G) U1 K1.
Proof.
 intros e e1 P l W1 Hka I RG HKU HK1 Pt DW L Hn HU HK Ri G0.
 assert (K3:(3<=ka)%nat) by lia.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 destruct (lin3ex6_next.widths_wide ka (S i) Hka ltac:(lia)) as (Wa & Wb). unfold childH in Wa,Wb.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:((clear - Wa; lia)))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 set (x1:=xinR e x u rs G) in *.
 assert (Hin1:forall m, (m<=U1)%nat -> lin3h32_line.massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)).
 { intros m Hm. exact (lin3h42_mass.input_lawQ e W x U K RG e1 u rs G m EL EK L Hn ltac:((clear - ER HU Hm e1; lia)) ltac:((clear - HK Hm e1; lia)) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x1 0%nat).
 { assert (Y2:0<=dkap e) by exact (lin3e305_room.kap_all ka (S i) K3).
   assert (Lo1:1<=dlo e) by (change (1<=Z.of_N (RloG cl (lin3e38_lvl.PL ka (S (S i)))));unfold lin3e15_ucls.RloG;(clear - e1;lia)).
   exact (lin3h42_nine.born_floor e W x U K u rs G RG Y2 Lo1 L Hn ltac:((clear - ER HK1 HU e1; lia)) ltac:((clear - HK e1; lia)) Ri G0). }
 assert (Hl4:4<=l) by exact Hl.
 pose proof (lin3h32_line.cf_pos l u (length rs-1) Hl4) as Cb0.
 set (V0:=cfL l u (length rs-1)*W) in *.
 assert (V00:0<=V0) by (apply Z.mul_nonneg_nonneg;[(clear - Cb0 l; lia)|exact HW]).
 assert (M0:vL (dlam e1) (dkap e1) (x1 0%nat)=factor P l*V0).
 { pose proof (Hin1 0%nat ltac:(clear;lia)) as M0. unfold lin3h32_line.massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 assert (L1:4<=dlam e1) by (change (4<=lamT (S (S i)));pose proof (lin3h41_four.lam_low (S (S i)));lia).
 assert (L2:2<=l) by (clear - Hl4 l;lia).
 assert (W10:0<=W1).
 { unfold W1. apply Z.mul_nonneg_nonneg;[|exact V00].
   pose proof (lin3e302_positive.factor_pos P l ltac:(lia)). clear - H P l;lia. }
 assert (OKr:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> lin3h32_line.massG e1 W1 (cfL (dlam e1) u1 k1) v -> dlo e1<=v<=dM e1).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (dlam e1) u1 k1 L1) as C5.
   pose proof (lin3h42_nine.cf_rect (dlam e1) u1 k1 U1 K1 L1 Hk Hu Hkk HK1) as C5t.
   exact (window (dlam e1) (dkap e1) (dlo e1) (dM e1) W1 v (x1 0%nat) (cfL (dlam e1) u1 k1) U1 K1 L1 W10 HK1 (conj C5 C5t) M0 M (Z.le_trans _ _ _ (low_end ka i K3) Lo0) Pt). }
 exact (lin3ex6_rect.carried_rect ka (S i) ucb3 (span ka (S i)) a b w W1 x1 U1 K1 Hka ltac:((clear - I; lia)) (or_intror (conj (le_n_S _ _ (proj1 I)) eq_refl)) DW
  (lin3ex6_next.tower_wide ka (S i) a b w Hka ltac:((clear - I; lia))) W10 Hin1 ltac:(intros u1 k1 v Hk Hu Hkk M;exact (OKr u1 k1 v ltac:(clear - Hk;(clear - Hk; lia)) Hu Hkk M))).
Qed.
Theorem four_tightL ka w a b w' c0 x U3 K3 u rs G U5 K5 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) u (length rs-1)*W) in
 (9<=ka)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
 (K5<=U5)%nat -> priceTest (lamT 3) (threshold ka 3) (lamT 3^Z.of_nat U5*W5) K5 ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3 /\ length rs+2<=u)%nat -> (u+4*U5+8<=U3)%nat -> (length rs+2*U5+4<=K3)%nat ->
 rich P G -> readyGap e (rs,G,None,None) ->
 rowRect e5 W5 (xinR e x u rs G) U5 K5.
Proof.
 intros e e5 P W W5 K RG HKU C0 D0 HK5 Pt L Hn HU3 HK3 Ri G0. destruct Hn as (Hn1 & Hn2 & Dn). pose proof (conj Hn1 Hn2) as Hn.
 assert (K3':(3<=ka)%nat) by lia. assert (K6:(6<=ka)%nat) by lia.
 pose proof RG as (_ & _ & _ & _ & HW & _).
 pose proof (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' K3') as (EP & EL & EK & ER). fold e e5 in EP,EL,EK,ER.
 assert (El4:dlam e=lamT 2) by reflexivity.
 assert (El5:dlam e5=lamT 3) by reflexivity.
 pose proof (lin3h41_four.lam_low 2) as L2. pose proof (lin3h41_four.lam_low 3) as L3.
 pose proof (lin3e305_room.kap_all ka 3 K3') as Y3.
 pose proof (regA_PL ka 3 K3') as R. change (lin3e38_lvl.PL ka 3) with P in R.
 set (x5:=xinR e x u rs G) in *.
 assert (Hin5:forall m, (m<=U5)%nat -> lin3h32_line.massG e5 W5 (dlam e5^Z.of_nat m) (x5 m)).
 { intros m Hm. exact (lin3h42_mass.input_lawQ e W x U3 K3 RG e5 u rs G m EL EK L Hn ltac:(clear - HU3 Hm L3 e5;lia) ltac:(clear - ER HK3 Hm L3 e5;lia) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x5 0%nat).
 { exact (lin3h42_nine.born_floor e W x U3 K3 u rs G RG (lin3e305_room.kap_all ka 2 K3')
      ltac:(change (dlo e) with (lin3e40_w4.lo4K ka);unfold lin3e40_w4.lo4K,lin3e15_ucls.RloG;(clear - L3 e5; lia))
      L Hn ltac:((clear - HU3 L3 e5; lia)) ltac:((clear - HK3 L3 e5; lia)) Ri G0). }
 pose proof (lin3h32_line.cf_pos (lamT 2) u (length rs-1) L2) as CF.
 assert (D1:lin3ex6_wave.carried ka 2 W5) by exact (lin3ex6_wave.carried_four ka c0 u (length rs-1) K6 D0 ltac:(clear - Dn Hn1 Hn2 L3 e5;lia) ltac:(clear - Dn Hn1 L3 e5;lia)). clear D0. rename D1 into D0.
 set (cf:=cfL (lamT 2) u (length rs-1)) in *.
 pose proof (lin3e302_positive.factor_pos P (lamT 2) ltac:(clear - L2;lia)) as FP.
 assert (V00:0<=cf*W) by (apply Z.mul_nonneg_nonneg;(clear - CF HW W cf;lia)).
 assert (W50:0<=W5) by (unfold W5;apply Z.mul_nonneg_nonneg;(clear - FP P V00 W cf;lia)).
 set (v0:=x5 0%nat) in *.
 assert (M0:vL (dlam e5) (dkap e5) v0=factor P (lamT 2)*(cf*W)).
 { pose proof (Hin5 0%nat ltac:(clear;lia)) as M0. fold v0 in M0. unfold lin3h32_line.massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 destruct (lin3ex6_next.widths_wide ka 2 K6 ltac:(clear - K6;lia)) as (W1 & W2).
 assert (Wd:(2*S (ka+11)<=PbK ka)%nat) by (unfold lin3e581_range.childH,lin3e270_range.span in W1;(clear - W1;lia)).
 assert (OK:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> lin3h32_line.massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   dlo e5<=v<=dM e5).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (lamT 3) u1 k1 L3) as C5.
   pose proof (lin3h42_nine.cf_rect (lamT 3) u1 k1 U5 K5 L3 Hk Hu Hkk HK5) as C5t.
   exact (window (lamT 3) (kapT ka 3) (dlo e5) (dM e5) W5 v v0 (cfL (lamT 3) u1 k1) U5 K5 L3 W50 HK5 (conj C5 C5t) M0 M
     (Z.le_trans _ _ _ (lin3e415_join.fifth_low P (proj1 R)) Lo0) Pt). }
 exact (lin3ex6_rect.carried_rect ka 2 lin3e40_x.ucf3A (ka+11) a b w' W5 x5 U5 K5 K6 ltac:(clear - K6;lia) (or_introl (conj eq_refl eq_refl)) D0
  (lin3e267_class.fifth_ok ka a b w' K3') W50 Hin5 ltac:(intros u1 k1 v Hk Hu Hkk M;exact (OK u1 k1 v ltac:(clear - Hk;lia) Hu Hkk M))).
Qed.
Theorem next_tightX ka i cl h kc jc kk a b w W x U K U1 K1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> rowRect e W x U K -> (K<=U)%nat ->
 (K1<=U1)%nat -> priceTest (dlam e1) (threshold ka (S (S i))) (dlam e1^Z.of_nat U1*W1) K1 ->
 lin3ex6_wave.carried ka (S i) W1 ->
 (16<=U)%nat -> (12+4*U1<=U)%nat -> (6+2*U1<=K)%nat ->
 rowRect e1 W1 (childClock e (x 0%nat)) U1 K1.
Proof.
 intros e e1 P l W1 K6 I R HKU HK1 Sl D1 H16 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3ex6u_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (next_tight0 ka i cl h kc jc kk a b w W x U K 4 (rowList e (x 0%nat) 5) G U1 K1) as T.
 cbv zeta in T. fold e e1 P l in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W1 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 pose proof (T K6 I R HKU HK1 Sl D1 (lin3ex6u_c_h50_bridge.ladder_list e W x U K R 4) ltac:(clear;lia) ltac:(clear - HU;lia) ltac:(clear - HK;lia) Ri G0)
   as R1.
 assert (Ch:lin3e41_tow.ChD e e1).
 { destruct (lin3ex6_next.widths_wide ka (S i) K6 ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w ltac:(clear - K6;lia) ltac:(clear - Wa;lia)). }
 apply (lin3ex6u_c_i27_rect.rect_clock e e1 W1 _ (x 0%nat) U1 K1 Ch R1).
 exact (lin3h52_entry.xin_clock e W x U K R 0%nat 0%nat G ltac:(clear - H16;lia) ltac:(clear - HK HK1;lia)).
Qed.
Theorem four_tightX ka w a b w' c0 x U3 K3 U5 K5 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
 (K5<=U5)%nat -> priceTest (lamT 3) (threshold ka 3) (lamT 3^Z.of_nat U5*W5) K5 ->
 (16<=U3)%nat -> (12+4*U5<=U3)%nat -> (6+2*U5<=K3)%nat ->
 rowRect e5 W5 (childClock e (x 0%nat)) U5 K5.
Proof.
 intros e e5 P W W5 K R HKU C0 D0 HK5 Sl H16 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3ex6u_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (four_tightL ka w a b w' c0 x U3 K3 4 (rowList e (x 0%nat) 5) G U5 K5) as T.
 cbv zeta in T. fold e e5 P W in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W5 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 pose proof (T K R HKU C0 D0 HK5 Sl (lin3ex6u_c_h50_bridge.ladder_list e W x U3 K3 R 4) ltac:(clear;lia) ltac:(clear - HU;lia) ltac:(clear - HK;lia) Ri G0)
   as R1.
 assert (Ch:lin3e41_tow.ChD e e5) by exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' ltac:(lia)).
 apply (lin3ex6u_c_i27_rect.rect_clock e e5 W5 _ (x 0%nat) U5 K5 Ch R1).
 exact (lin3h52_entry.xin_clock e W x U3 K3 R 0%nat 0%nat G ltac:(clear - H16;lia) ltac:(clear - HK;lia)).
Qed.
End lin3xk4_tight.

Module lin3xw3_top.
(* The top dates from two statements about prices of single rows. A row's deck (rD k j, rR k j) does not depend on any date; its date is rU k j = limitAt
   (rD k j) (rR k j) (rM k j) with the deadline rM k (S j) = thirdLength (rU k j).
   NatLow k : row 0's deadline is at least Lk (k-5), and each row j stays under its ceiling before date Lk (k-5-j) (Lk 0 = 49, Lk 1 = 207, Lk 2 = 838, Lk
   (d+1) = 4 Lk d + 9 from d = 2 on);
   NatUp k : the row at depth 3 (j = k-8) is over its ceiling at some date <= 3364.
   Together they give: every row j is at least Lk (k-5-j) (low_all), rU k (k-8) <= 3364, and rU k (k-7) = 838, rU k (k-6) = 207, rU k (k-5) = 49, each
   equal to its deadline (top_values); hence topDates k for every k >= 8 (top_of). *)
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation dM := lin3e41_tow.dM.
Fixpoint Lthree (e:nat) : nat := match e with 0 => 838 | S f => 4*Lthree f+9 end.
Definition Lk (d:nat) : nat := match d with 0 => 49 | 1 => 207 | S (S e) => Lthree e end.
Definition NatLow (k:nat) : Prop :=
 Lk (k-5)<=rM k 0 /\ forall j,j+5<=k -> forall h,h<Lk (k-5-j) -> (rowPrice (rD k j) (rR k j) h<=dM (rD k j))%Z.
Definition NatUp (k:nat) : Prop :=
 exists h,h<=3364 /\ (dM (rD k (k-8))<rowPrice (rD k (k-8)) (rR k (k-8)) h)%Z.

Lemma third_L d : thirdLength (Lk (S d))=Lk d.
Proof.
 unfold thirdLength. destruct d as [|[|e]];[reflexivity|reflexivity|].
 change (Lk (S (S (S e)))) with (4*Lk (S (S e))+9). replace (4*Lk (S (S e))+9-9) with (Lk (S (S e))*4) by lia.
 apply Nat.div_mul. discriminate.
Qed.
Lemma third_mono u v : u<=v -> thirdLength u<=thirdLength v.
Proof. intro H. unfold thirdLength. apply Nat.div_le_mono;lia. Qed.

(* limitAt: at least L when no date before L is over the ceiling; at most any date over the ceiling *)
Lemma limit_ge d r m L : L<=m -> (forall h,h<L -> (rowPrice d r h<=dM d)%Z) -> L<=limitAt d r m.
Proof.
 intros M H. destruct (lin3e653_find.limit_spec d r m) as (U & E & B). set (u:=limitAt d r m) in *. clearbody u.
 destruct (le_lt_dec L u) as [G|G];[exact G|exfalso]. destruct E as [E|E];[lia|]. specialize (H u G). lia.
Qed.
Lemma limit_most d r m h : (dM d<rowPrice d r h)%Z -> limitAt d r m<=h.
Proof.
 intro H. destruct (lin3e653_find.limit_spec d r m) as (U & E & B). set (u:=limitAt d r m) in *. clearbody u.
 destruct (le_lt_dec u h) as [G|G];[exact G|exfalso]. specialize (B h G). lia.
Qed.
Lemma date_le k j : 6<=k -> rU k j<=rM k j.
Proof. intro K. exact (proj1 (lin3xu0_row.date_stop k j K)). Qed.

Theorem low_all k : 6<=k -> NatLow k -> forall i,i+5<=k -> Lk (k-5-i)<=rU k i.
Proof.
 intros K (R0 & Lw). intro i. induction i as [|i IH];intro I.
 - rewrite (lin3xu0_row.date_is k 0 K). rewrite Nat.sub_0_r. apply limit_ge;[exact R0|].
   intros h H. apply (Lw 0 I h). rewrite Nat.sub_0_r. exact H.
 - specialize (IH ltac:(lia)). rewrite (lin3xu0_row.date_is k (S i) K). apply limit_ge;[|exact (Lw (S i) I)].
   change (rM k (S i)) with (thirdLength (rU k i)). replace (k-5-i) with (S (k-5-S i)) in IH by lia.
   rewrite <-third_L. exact (third_mono _ _ IH).
Qed.

Theorem up_eight k : 6<=k -> NatUp k -> rU k (k-8)<=3364.
Proof.
 intros K (h & H & P). rewrite (lin3xu0_row.date_is k (k-8) K). pose proof (limit_most _ _ (rM k (k-8)) _ P). lia.
Qed.

Theorem top_values k : 8<=k -> NatLow k -> NatUp k ->
 rU k (k-8)<=3364 /\ rU k (k-7)=838 /\ rM k (k-7)=838 /\ rU k (k-6)=207 /\ rM k (k-6)=207 /\ rU k (k-5)=49 /\ rM k (k-5)=49.
Proof.
 intros K L U. assert (K7:6<=k) by lia. pose proof (low_all k K7 L) as Lo. pose proof (up_eight k K7 U) as U8.
 pose proof (Lo (k-8) ltac:(lia)) as L8. replace (k-5-(k-8)) with 3 in L8 by lia. change (Lk 3) with 3361 in L8.
 pose proof (Lo (k-7) ltac:(lia)) as L7. replace (k-5-(k-7)) with 2 in L7 by (clear - K K7;lia). change (Lk 2) with 838 in L7.
 pose proof (Lo (k-6) ltac:(lia)) as L6. replace (k-5-(k-6)) with 1 in L6 by (clear - K7;lia). change (Lk 1) with 207 in L6.
 pose proof (Lo (k-5) ltac:(lia)) as L5. replace (k-5-(k-5)) with 0 in L5 by (clear - K7;lia). change (Lk 0) with 49 in L5.
 assert (M7:rM k (k-7)=838).
 { replace (k-7) with (S (k-8)) by (clear - K;lia). change (rM k (S (k-8))) with (thirdLength (rU k (k-8))).
   pose proof (third_mono _ _ L8) as A. pose proof (third_mono _ _ U8) as B.
   assert (thirdLength 3361=838) by reflexivity. assert (thirdLength 3364=838) by reflexivity. lia. }
 pose proof (date_le k (k-7) K7) as D7. assert (E7:rU k (k-7)=838) by lia.
 assert (M6:rM k (k-6)=207).
 { replace (k-6) with (S (k-7)) by (clear - K K7;lia). change (rM k (S (k-7))) with (thirdLength (rU k (k-7))). rewrite E7. reflexivity. }
 pose proof (date_le k (k-6) K7) as D6. assert (E6:rU k (k-6)=207) by (clear - D6 L6 M6;lia).
 assert (M5:rM k (k-5)=49).
 { replace (k-5) with (S (k-6)) by (clear - K7;lia). change (rM k (S (k-6))) with (thirdLength (rU k (k-6))). rewrite E6. reflexivity. }
 pose proof (date_le k (k-5) K7) as D5. assert (E5:rU k (k-5)=49) by lia.
 repeat split;assumption.
Qed.

(* The top three dates. *)
Theorem top_of k : 8<=k -> NatLow k -> NatUp k -> lin3xv6_cover.topDates k.
Proof.
 intros K L U. destruct (top_values k K L U) as (_ & E7 & M7 & E6 & M6 & E5 & M5). unfold lin3xv6_cover.topDates.
 rewrite E7,E6,E5,M5. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[left;rewrite M7;reflexivity|reflexivity]]]].
Qed.

(* the floor Lk grows with the depth; an untied row is at least 3361 (the top three rows are tied) *)
Lemma Lthree_mono e f : e<=f -> Lthree e<=Lthree f.
Proof. intro H. induction H as [|f H IH];[apply le_n|]. cbn [Lthree]. lia. Qed.
Lemma Lk_three d : 3<=d -> 3361<=Lk d.
Proof. intro D. destruct d as [|[|[|e]]];try lia. change (Lk (S (S (S e)))) with (Lthree (S e)). pose proof (Lthree_mono 1 (S e) ltac:(lia)). cbn [Lthree] in *. lia. Qed.
Theorem untied_big k j : 8<=k -> NatLow k -> NatUp k -> j+5<=k -> rU k j<rM k j -> 3361<=rU k j.
Proof.
 intros K L U J T. destruct (top_values k K L U) as (_ & E7 & M7 & E6 & M6 & E5 & M5).
 destruct (le_lt_dec j (k-8)) as [G|G].
 - pose proof (low_all k ltac:(lia) L j J) as A. pose proof (Lk_three (k-5-j) ltac:(lia)). lia.
 - exfalso. assert (H:j=k-7 \/ j=k-6 \/ j=k-5) by lia. destruct H as [H|[H|H]];subst j;lia.
Qed.
End lin3xw3_top.

Module lin3xw7_link.
(* From a row to the row below it, from lin3exv_edge.four_between.
   down_safe : when row j+1 is under its ceiling at date u, row j is under its ceiling at date 4(u+3).
   This is an integer statement with the ceiling dM. *)
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation dP := lin3e41_tow.dP.
Local Ltac dv := first [lia|(apply Nat.div_le_upper_bound;lia)|(apply Nat.Div0.div_le_mono;lia)].

Lemma cap_nn k j : (6<=k)%nat -> (j+4<=k)%nat -> 0<=lin3e573_order.capital (rD k j) (rR k j).
Proof.
 intros K J. pose proof (lin3xu0_row.row_is k j K J) as R. unfold lin3e573_order.capital. rewrite (proj2 (proj2 (proj2 (proj2 R)))).
 exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k j ltac:(lia))).
Qed.
(* marker 0 is the smallest value at a date; the price uses u/2 markers *)
Lemma zero_le k j u : (6<=k)%nat -> (j+4<=k)%nat -> valueAt (rD k j) (rR k j) u 0<=rowPrice (rD k j) (rR k j) u.
Proof.
 intros K J. change (rowPrice (rD k j) (rR k j) u) with (valueAt (rD k j) (rR k j) u (u/2)).
 apply lin3e573_order.mark_order;[exact (proj1 (lin3xu0_row.row_is k j K J))|exact (cap_nn k j K J)|dv..].
Qed.
Lemma price_mono k j u v : (6<=k)%nat -> (j+4<=k)%nat -> (u<=v)%nat -> rowPrice (rD k j) (rR k j) u<=rowPrice (rD k j) (rR k j) v.
Proof.
 intros K J U. change (rowPrice (rD k j) (rR k j) u) with (valueAt (rD k j) (rR k j) u (u/2)). change (rowPrice (rD k j) (rR k j) v) with (valueAt (rD k j) (rR k j) v (v/2)).
 apply lin3e573_order.mark_order;[exact (proj1 (lin3xu0_row.row_is k j K J))|exact (cap_nn k j K J)|dv..].
Qed.

(* the scales: X = 4^P of row j, the next row's top is 65536 X^4; m = mm (lamT (j+1)) is at least 2^41 *)
Lemma scales k j : (6<=k)%nat -> (S j+4<=k)%nat ->
 let X:=4^Z.of_nat (lin3e38_lvl.PL k (S (S j))) in
 4*dM (rD k (S j))<=65536*X^4 /\ X-(12*Z.of_nat (dP (rD k j))+16)-3<=4*dM (rD k j) /\ 4*dM (rD k j)<=X /\ 24*Z.of_nat (dP (rD k j))+64<=X /\ 2^41<=lin3exv_law.mm (lin3e39_inst.lamT (S j)) /\ 1<=X.
Proof.
 intros K J X. pose proof (lin3xu0_row.row_money k (S j) K) as M1. rewrite (lin3xu0_row.row_size k (S j) K J) in M1.
 change (lin3e38_lvl.PL k (S (S (S j)))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k (S (S j)))) in M1. unfold lin3e20_zone.Pnx in M1.
 replace (4^Z.of_nat (4*lin3e38_lvl.PL k (S (S j))+8)) with (65536*X^4) in M1
   by (unfold X;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia;set (p:=Z.of_nat (lin3e38_lvl.PL k (S (S j))));
       replace (Z.of_nat 4*p) with (p*4) by lia;rewrite Z.pow_mul_r by lia;change (4^Z.of_nat 8) with 65536;ring).
 pose proof (lin3xu0_row.row_ceiling k j K) as C. pose proof (lin3xu0_row.row_size k j K ltac:(lia)) as Sz. pose proof (lin3xu0_row.row_wide k j K ltac:(lia)) as W.
 pose proof (lin3xv6_kind.tops _ W) as T. rewrite Sz in T,C|-*. fold X in T. unfold lin3e586_gain.ceiling in C. fold X in C.
 pose proof (Z.mul_div_le (X-(12*Z.of_nat (lin3e38_lvl.PL k (S (S j)))+16)) 4 ltac:(lia)) as D1.
 pose proof (Z.mod_pos_bound (X-(12*Z.of_nat (lin3e38_lvl.PL k (S (S j)))+16)) 4 ltac:(lia)) as D2.
 pose proof (Z.div_mod (X-(12*Z.of_nat (lin3e38_lvl.PL k (S (S j)))+16)) 4 ltac:(lia)) as D3.
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big (S j)))) as Mb.
 split;[exact M1|]. split;[lia|]. split;[lia|]. split;[exact T|]. split;[exact Mb|]. unfold X. apply (Z.pow_le_mono_r 4 0);lia.
Qed.

Theorem down_safe k j u : (6<=k)%nat -> (S j+4<=k)%nat ->
 rowPrice (rD k (S j)) (rR k (S j)) u<=dM (rD k (S j)) -> rowPrice (rD k j) (rR k j) (4*(u+3))<=dM (rD k j).
Proof.
 intros K J H. pose proof (lin3exv_edge.row_linked k j _ _ _ _ (u+3) K (lin3xu0_row.row_is k j K ltac:(lia)) (lin3xu0_row.row_is k (S j) K J) ltac:(lia)) as Lk.
 destruct (lin3exv_edge.four_between k (S j) _ _ K Lk) as [F _]. replace (u+3-3)%nat with u in F by lia.
 change (rowPrice (rD k j) (rR k j) (4*(u+3))) with (valueAt (rD k j) (rR k j) (4*(u+3)) (4*(u+3)/2)). replace (4*(u+3)/2)%nat with (2*(u+3))%nat by (apply Nat.div_unique with 0%nat;lia).
 pose proof (zero_le k (S j) u K J) as Z0. destruct (scales k j K J) as (M1 & M2 & M3 & T & Mb & X1).
 set (X:=4^Z.of_nat (lin3e38_lvl.PL k (S (S j)))) in *. set (m:=lin3exv_law.mm (lin3e39_inst.lamT (S j))) in *.
 set (x:=valueAt (rD k j) (rR k j) (4*(u+3)) (2*(u+3))) in *. set (x':=valueAt (rD k (S j)) (rR k (S j)) u 0) in *.
 set (P:=Z.of_nat (dP (rD k j))) in *. set (y:=dM (rD k (S j))) in *. clearbody X m x x' P y.
 assert (A:x'+65*X<=16384*X^4+65*X) by lia.
 assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 destruct (Z_le_gt_dec (8*x) X) as [G|G];[lia|exfalso].
 assert (C:(m-2)*(262144*X^3)*X<(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_lt_mono_pos_l;[nia|lia]).
 replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by (clear - B C F Mb X1 X4;nia). nia.
Qed.
End lin3xw7_link.

Module lin3xw7_top.
(* NatLow (lin3xw3_top) from three prices at the top rows.
   TopSafe k: row 0's deadline >= Lk (k-5), and the top rows are under their ceilings at the last date before their floor:
   row k-5 at 48, row k-6 at 206, row k-7 at 837.  Then every deeper row j is under its ceiling before Lk (k-5-j) (lin3xw7_link.down_safe:
   Lk (d+1) - 1 = 4 (Lk d - 1 + 3) from d = 2 on).  So NatLow is three single-price facts, plus the root's deadline. *)
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation dM := lin3e41_tow.dM.
Local Notation Lk := lin3xw3_top.Lk.
Definition TopSafe (k:nat) : Prop :=
 Lk (k-5)<=rM k 0 /\ (rowPrice (rD k (k-5)) (rR k (k-5)) 48<=dM (rD k (k-5)))%Z /\
 (rowPrice (rD k (k-6)) (rR k (k-6)) 206<=dM (rD k (k-6)))%Z /\ (rowPrice (rD k (k-7)) (rR k (k-7)) 837<=dM (rD k (k-7)))%Z.

Lemma Lk_pos d : 49<=Lk d.
Proof.
 destruct d as [|[|e]];cbn;try lia. change (49<=lin3xw3_top.Lthree e). induction e as [|e IH];cbn [lin3xw3_top.Lthree];lia.
Qed.

Theorem natlow_of_top k : 8<=k -> TopSafe k -> lin3xw3_top.NatLow k.
Proof.
 intros K (R0 & S0 & S1 & S2). split;[exact R0|].
 assert (G:forall i,i<=k-5 -> (rowPrice (rD k (k-5-i)) (rR k (k-5-i)) (Lk i-1)<=dM (rD k (k-5-i)))%Z).
 { intro i. induction i as [|i IH];intro I.
   - rewrite Nat.sub_0_r. exact S0.
   - destruct i as [|[|e]].
     + replace (k-5-1) with (k-6) by lia. exact S1.
     + replace (k-5-2) with (k-7) by lia. exact S2.
     + specialize (IH ltac:(lia)). replace (k-5-S (S e)) with (S (k-5-S (S (S e)))) in IH by lia.
       pose proof (lin3xw7_link.down_safe k (k-5-S (S (S e))) _ ltac:(lia) ltac:(lia) IH) as D.
       pose proof (Lk_pos (S (S e))) as P.
       replace (4*(Lk (S (S e))-1+3)) with (Lk (S (S (S e)))-1) in D by (change (Lk (S (S (S e)))) with (4*Lk (S (S e))+9);lia). exact D. }
 intros j J h H. pose proof (G (k-5-j) ltac:(lia)) as Gj. replace (k-5-(k-5-j)) with j in Gj by lia.
 refine (Z.le_trans _ _ _ (lin3xw7_link.price_mono k j h (Lk (k-5-j)-1) ltac:(lia) ltac:(lia) ltac:(lia)) Gj).
Qed.
End lin3xw7_top.

Module lin3xw9_root.
(* Row 0 under its ceiling at u  ->  the root is still under its limit at 4(u+3)-1, so rootDate >= 4(u+3).
   This is lin3xw7_link.down_safe for the root, from lin3exv_edge.root_linked / four_between at i = 0 (the root is the row "below" row 0).
   deadline : row 0 under its ceiling at Lk (k-5) - 1  ->  Lk (k-5) <= rM k 0  (row 0's deadline, the first clause of TopSafe). *)
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation increase := lin3e547_product.increase.
Lemma inc_mono (q Q:nat) : (q<=Q)%nat -> increase q<=increase Q.
Proof.
 intro H. induction H as [|Q H IH];[lia|]. destruct (lin3h68_root.increase_step Q) as (A & B). change lin3e27_geo.lam2 with 68317413376 in B. lia.
Qed.
Lemma limit_down k (q Q:nat) : (6<=k)%nat -> (q<=Q)%nat -> lin3e546_gate.rootLimit k Q -> lin3e546_gate.rootLimit k q.
Proof.
 intros K H L. apply lin3e547_product.full_limit. apply lin3e547_product.full_limit in L. pose proof (inc_mono q Q H) as I.
 assert (S0:0<=lin3e547_product.startMass k) by (rewrite lin3w13_rootg.start_form;pose proof (lin3w13_rootg.due_nn k K);pose proof (lin3w13_rootg.kap_nn k K);lia).
 refine (Z.le_trans _ _ _ _ L). apply Z.mul_le_mono_nonneg_r;[exact S0|exact I].
Qed.
Lemma date_after k (Q:nat) : (6<=k)%nat -> lin3e546_gate.rootLimit k Q -> (Q<rootDate k)%nat.
Proof.
 intros K L. destruct (lin3e671_law.root_date k K) as (_ & N). destruct (Nat.lt_ge_cases Q (rootDate k)) as [H|H];[exact H|].
 exfalso. exact (N (limit_down k _ _ K H L)).
Qed.

Theorem root_safe k t : (6<=k)%nat -> (3<=t)%nat -> rowPrice (rD k 0) (rR k 0) (t-3)<=dM (rD k 0) -> (4*t<=rootDate k)%nat.
Proof.
 intros K T H. pose proof (lin3exv_edge.root_linked k (rD k 0) (rR k 0) t K (lin3xu0_row.row_is k 0 K ltac:(lia)) T) as Lk.
 destruct (lin3exv_edge.four_between k 0 _ _ K Lk) as [F _].
 pose proof (lin3xw7_link.zero_le k 0 (t-3) K ltac:(lia)) as Z0.
 pose proof (lin3xu0_row.row_money k 0 K) as M1. rewrite (lin3xu0_row.row_size k 0 K ltac:(clear - K;lia)) in M1.
 pose proof (lin3w11_rows.size_ge k 0 K) as Sg.
 change (lin3e38_lvl.PL k (S (S 0))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k 1)) in M1,Sg. unfold lin3e20_zone.Pnx in M1,Sg.
 set (U:=lin3e38_lvl.PL k 1) in *. set (X:=4^Z.of_nat U) in *.
 replace (4^Z.of_nat (4*U+8)) with (65536*X^4) in M1
   by (unfold X;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by (clear - Sg U;lia);replace (Z.of_nat 4*Z.of_nat U) with (Z.of_nat U*4) by (clear - U;lia);rewrite Z.pow_mul_r by (clear - U;lia);change (4^Z.of_nat 8) with 65536;ring).
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big 0))) as Mb.
 assert (XU:256*(Z.of_nat U-4)<=X).
 { unfold X. replace (Z.of_nat U) with (4+(Z.of_nat U-4)) at 2 by lia. rewrite Z.pow_add_r by lia. change (4^4) with 256.
   pose proof (Z.pow_gt_lin_r 4 (Z.of_nat U-4) ltac:(clear;lia) ltac:(clear - Mb Sg U X;lia)). clear - H0 Mb Sg U X;lia. }
 set (x:=valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (4*t-1) (2*t)) in *.
 set (x':=valueAt (rD k 0) (rR k 0) (t-3) 0) in *. set (m:=lin3exv_law.mm (lin3e39_inst.lamT 0)) in *.
 set (y:=dM (rD k 0)) in *. set (p:=rowPrice (rD k 0) (rR k 0) (t-3)) in *.
 assert (X1:1<=X) by (unfold X;apply (Z.pow_le_mono_r 4 0);lia).
 assert (G:8*x<=X).
 { clearbody x x' m y p X. destruct (Z_le_gt_dec (8*x) X) as [G|G];[exact G|exfalso].
   assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;(clear - X1;lia)).
   assert (C:(m-2)*(262144*X^3)*X<(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_lt_mono_pos_l;[nia|lia]).
   assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - H M1 Mb X1 Z0;lia)).
   replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by (clear - C F H M1 Mb Sg U X1 X4 XU Z0;nia). nia. }
 cut (4*t-1<rootDate k)%nat;[lia|]. apply (date_after k (4*t-1) K). apply lin3e547_product.full_limit.
 pose proof (lin3exv_rows.root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)) as E. fold x in E.
 assert (I:increase (4*t-1)=lin3e555_order.gainAt (lin3e39_inst.lamT 0) (4*t-1) (2*t)).
 { unfold lin3e547_product.increase,lin3e259_index.markerAt. cbv zeta. rewrite Nat.sub_diag,Nat.add_0_l.
   replace ((4*t-1+1)/2)%nat with (2*t)%nat by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);(clear - T X X1;lia)). reflexivity. }
 rewrite I,<-E. rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form. change (lin3e39_inst.kapT k 0) with (lin3e38_k2.kap2K k).
 change (lin3e39_inst.lamT 0-1) with 68317413375. change (lin3e223_place.upperP k) with U. fold X.
 pose proof (Z.mul_div_le (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (X-(12*Z.of_nat U+16)) 4 ltac:(clear;lia)) as D2.
 pose proof (Z.div_mod (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D3.
 assert (x<=(X-(12*Z.of_nat U+16))/4) by lia. clear - D2 G Sg U X X1 XU x;lia.
Qed.

Theorem deadline k : (8<=k)%nat -> rowPrice (rD k 0) (rR k 0) (lin3xw3_top.Lk (k-5)-1)<=dM (rD k 0) -> (lin3xw3_top.Lk (k-5)<=lin3xu0_row.rM k 0)%nat.
Proof.
 intros K H. pose proof (lin3xw7_top.Lk_pos (k-5)) as P. set (L:=lin3xw3_top.Lk (k-5)) in *.
 replace (L-1)%nat with (L+2-3)%nat in H by lia. pose proof (root_safe k (L+2) ltac:(lia) ltac:(lia) H) as R.
 change (lin3xu0_row.rM k 0) with (S ((rootDate k-12)/4)).
 assert (L-1<=(rootDate k-12)/4)%nat by (apply Nat.div_le_lower_bound;lia). lia.
Qed.
End lin3xw9_root.

Module lin3yb1_date.
(* The line's row dates as numbers, k = level n, m = the root's last call.
   The line's rows are not the decks rD, rR of pinch and fold (lin3xu0_row): their masses are massR k i / 16336 (lin3x12_line.line_two, line_three, line_mass), so their dates are other numbers.
   Table index i: 0 = row two, S j = row j+3.  lX k i u a = the value of row i at date u, marker a (lin3yb1_rect.value_is: the row's own valueAt), a number with no tape in it.
   lU k m i = the first date at which the price passes the ceiling, or the deadline lM k m i;  lM 0 = S m, lM (S i) = thirdLength (lU i)  (as lin3xu0_row, with S m for S (finalCall)).
   NatLowL, NatUpL: lin3xw3_top's NatLow, NatUp for these rows; low_line, tops_line : what they give. *)
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation massR := lin3w11_mass.massR.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation Lk := lin3xw3_top.Lk.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3w11_mass.massR Z.pow.
Definition lSz (k i:nat) : nat := PL k (S (S i)).
Definition lG (k i u a:nat) : Z := (gainAt (lamT (S i)) u a*massR k i)%Z.
Definition lX (k i u a:nat) : Z := ((lG k i u a/16336-kapT k (S i))/(lamT (S i)-1))%Z.
Definition lP (k i u:nat) : Z := lX k i u (u/2).
Definition lCeil (k i:nat) : Z := ((4^Z.of_nat (lSz k i)-(12*Z.of_nat (lSz k i)+16))/4)%Z.
Definition lOk (k i u:nat) : bool := (lP k i u<=?lCeil k i)%Z.
Fixpoint lU (k m i:nat) : nat := match i with 0 => lin3e653_find.boundary_at (lOk k 0) (S m) | S j => lin3e653_find.boundary_at (lOk k (S j)) (thirdLength (lU k m j)) end.
Definition lM (k m i:nat) : nat := match i with 0 => S m | S j => thirdLength (lU k m j) end.
Lemma lU_is k m i : lU k m i=lin3e653_find.boundary_at (lOk k i) (lM k m i). Proof. destruct i as [|i];reflexivity. Qed.

(* order between lX and the masses: no divisibility is needed *)
Theorem x_lt k i u a v : (lX k i u a<v <-> lG k i u a<16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) v)%Z.
Proof.
 pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20)%Z with 1048576%Z in L. unfold lX,lin3e27_geo.vL.
 generalize dependent (lamT (S i)). intros l L. generalize (lG k i u a) (kapT k (S i)). intros g kp.
 pose proof (Z.div_mod g 16336 ltac:(lia)) as E. pose proof (Z.mod_pos_bound g 16336 ltac:(lia)) as F. set (y:=(g/16336)%Z) in *.
 pose proof (Z.div_mod (y-kp) (l-1) ltac:(lia)) as E1. pose proof (Z.mod_pos_bound (y-kp) (l-1) ltac:(clear - F L;lia)) as F1. set (x:=((y-kp)/(l-1))%Z) in *. clearbody x y.
 split;intro H.
 - assert (A:((l-1)*(x+1)<=(l-1)*v)%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
 - destruct (Z_lt_ge_dec x v) as [G|G];[exact G|exfalso]. assert (A:((l-1)*v<=(l-1)*x)%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem ok_mass k i u : lOk k i u=true <-> (lG k i u (u/2)<16336*threshold k (S i))%Z.
Proof.
 unfold lOk,lP. rewrite Z.leb_le. rewrite <-Z.lt_succ_r. rewrite x_lt. unfold threshold. cbv zeta. unfold lCeil,lSz,Z.succ. reflexivity.
Qed.
Theorem date_line k m i : lU k m i<=lM k m i /\ (lU k m i=lM k m i \/ (lCeil k i<lP k i (lU k m i))%Z) /\ forall u,u<lU k m i -> lOk k i u=true.
Proof.
 rewrite lU_is. destruct (lin3e653_find.boundary_spec (lOk k i) (lM k m i)) as (A & B & C). split;[exact A|]. split;[|exact C].
 destruct B as [B|B];[left;exact B|right]. unfold lOk in B at 1. apply Z.leb_gt in B. exact B.
Qed.

Lemma Lthree_big e : 838<=lin3xw3_top.Lthree e. Proof. induction e as [|e IH];cbn [lin3xw3_top.Lthree];lia. Qed.
Fixpoint Fl (e:nat) : nat := match e with 0 => 49 | S f => 4*Fl f+9 end.
Lemma Fl_low e : 49<=Fl e. Proof. induction e as [|e IH];cbn [Fl];lia. Qed.
Lemma Fl_third e : thirdLength (Fl (S e))=Fl e.
Proof. unfold lin3e565_tail.thirdLength. cbn [Fl]. replace (4*Fl e+9-9) with (Fl e*4) by lia. apply Nat.div_mul. discriminate. Qed.
Lemma Fl_room e : 2<=e -> 8*(e+7)+400<=Fl e.
Proof. intro E. induction E as [|e E IH];[cbn;lia|]. cbn [Fl]. lia. Qed.
Section Top.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Definition NatLowL : Prop := Lk (k-5)<=S m /\ forall j,j+5<=k -> forall h,h<Lk (k-5-j) -> lOk k j h=true.
Definition NatUpL : Prop := exists h,h<=3364 /\ lOk k (k-8) h=false.
Lemma date_ge i L : L<=D i -> (forall h,h<L -> lOk k i h=true) -> L<=U i.
Proof.
 intros A H. destruct (date_line k m i) as (_ & E & _). destruct (le_lt_dec L (U i)) as [G|G];[exact G|exfalso].
 destruct E as [E|E];[lia|]. specialize (H _ G). unfold lOk in H. apply Z.leb_le in H. lia.
Qed.
Lemma date_most i h : lOk k i h=false -> U i<=h.
Proof.
 intro H. destruct (date_line k m i) as (_ & _ & B). destruct (le_lt_dec (U i) h) as [G|G];[exact G|exfalso]. rewrite (B h G) in H. discriminate H.
Qed.
Lemma date_dead i : U i<=D i. Proof. exact (proj1 (date_line k m i)). Qed.
Lemma dead_S i : D (S i)=thirdLength (U i). Proof. reflexivity. Qed.
Theorem low_line : NatLowL -> forall i,i+5<=k -> Lk (k-5-i)<=U i.
Proof.
 intros (R0 & Lw) i. induction i as [|i IH];intro I.
 - rewrite Nat.sub_0_r. apply date_ge;[exact R0|]. intros h H. apply (Lw 0 I h). rewrite Nat.sub_0_r. exact H.
 - specialize (IH ltac:(lia)). apply date_ge;[|exact (Lw (S i) I)]. rewrite dead_S. replace (k-5-i) with (S (k-5-S i)) in IH by lia.
   rewrite <-lin3xw3_top.third_L. exact (lin3xw3_top.third_mono _ _ IH).
Qed.
Theorem tops_line : 8<=k -> NatLowL -> NatUpL ->
 U (k-7)=838 /\ D (k-7)=838 /\ U (k-6)=207 /\ D (k-6)=207 /\ U (k-5)=49 /\ D (k-5)=49.
Proof.
 intros K L (h & Hh & Hf). pose proof (low_line L) as Lo. pose proof (date_most _ _ Hf) as U8.
 pose proof (Lo (k-8) ltac:(lia)) as L8. replace (k-5-(k-8)) with 3 in L8 by lia. change (Lk 3) with 3361 in L8.
 pose proof (Lo (k-7) ltac:(clear - K;lia)) as L7. replace (k-5-(k-7)) with 2 in L7 by (clear - K;lia). change (Lk 2) with 838 in L7.
 pose proof (Lo (k-6) ltac:(lia)) as L6. replace (k-5-(k-6)) with 1 in L6 by (clear - K;lia). change (Lk 1) with 207 in L6.
 pose proof (Lo (k-5) ltac:(lia)) as L5. replace (k-5-(k-5)) with 0 in L5 by lia. change (Lk 0) with 49 in L5.
 assert (M7:D (k-7)=838).
 { replace (k-7) with (S (k-8)) by (clear - K;lia). rewrite dead_S.
   pose proof (lin3xw3_top.third_mono _ _ L8) as A. pose proof (lin3xw3_top.third_mono (U (k-8)) 3364 ltac:(clear - Hh U8;lia)) as B.
   assert (thirdLength 3361=838) by reflexivity. assert (thirdLength 3364=838) by reflexivity. clear - A B H H0;lia. }
 pose proof (date_dead (k-7)) as D7. assert (E7:U (k-7)=838) by lia.
 assert (M6:D (k-6)=207) by (replace (k-6) with (S (k-7)) by (clear - K;lia);rewrite dead_S,E7;reflexivity).
 pose proof (date_dead (k-6)) as D6. assert (E6:U (k-6)=207) by (clear - D6 L6 M6;lia).
 assert (M5:D (k-5)=49) by (replace (k-5) with (S (k-6)) by lia;rewrite dead_S,E6;reflexivity).
 pose proof (date_dead (k-5)) as D5. assert (E5:U (k-5)=49) by (clear - D5 L5 M5;lia).
 repeat split;assumption.
Qed.
(* the top dates (lin3xv6_cover.topDates for the line's rows) *)
Definition topDatesL : Prop := U (k-7)=838 /\ D (k-7)=838 /\ U (k-6)=207 /\ D (k-6)=207 /\ U (k-5)=49 /\ D (k-5)=49.
Theorem top_of_nat : 8<=k -> NatLowL -> NatUpL -> topDatesL.
Proof. intros K L Up. exact (tops_line K L Up). Qed.
(* every date from the top date alone: a row's date is at most the deadline thirdLength of the date below it (as lin3xw3_low) *)
Theorem low_top : 49<=U (k-5) -> forall i,i+5<=k -> Fl (k-5-i)<=U i.
Proof.
 intro T. assert (G:forall e,e<=k-5 -> Fl e<=U (k-5-e)).
 { intro e. induction e as [|e IH];intro E.
   - rewrite Nat.sub_0_r. exact T.
   - specialize (IH ltac:(lia)). replace (k-5-e) with (S (k-5-S e)) in IH by lia. pose proof (date_dead (S (k-5-S e))) as B. rewrite dead_S in B.
     unfold lin3e565_tail.thirdLength in B. cbn [Fl]. pose proof (Fl_low e). pose proof (Nat.mul_div_le (U (k-5-S e)-9) 4). lia. }
 intros i I. replace i with (k-5-(k-5-i)) at 2 by lia. apply G. lia.
Qed.
End Top.

(* a date as index and slot *)
Definition sl (u:nat) : nat := (u-9) mod 4.
Lemma split_date u : 9<=u -> u=lin3e565_seed.thirdDate (thirdLength u)+sl u /\ sl u<=3.
Proof.
 intro H. unfold lin3e565_seed.thirdDate,thirdLength,sl. pose proof (Nat.div_mod_eq (u-9) 4). pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia.
Qed.
Lemma Lk_low d : 49<=Lk d. Proof. destruct d as [|[|e]];cbn [lin3xw3_top.Lk];[lia|lia|pose proof (Lthree_big e);lia]. Qed.

(* The numbers lin3ya3_rows wants: M = k-6; h2x, q2, Hf, qf from the dates; c from the sizes *)
Section Shape.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Local Notation M := (k-6).
Definition h2 : nat := thirdLength (U 0).
Definition s2 : nat := sl (U 0).
Definition hf (j:nat) : nat := thirdLength (U (S j)).
Definition sf (j:nat) : nat := sl (U (S j)).
Hypothesis K : 9<=k.
Hypothesis Tp : topDatesL k m.
Lemma Lo_top : forall i,i+5<=k -> Fl (k-5-i)<=U i.
Proof. pose proof Tp as (_ & _ & _ & _ & T & _). apply low_top;lia. Qed.
Lemma low49 i : i+5<=k -> 49<=U i.
Proof. intro I. pose proof (Lo_top i I). pose proof (Fl_low (k-5-i)). lia. Qed.
Lemma two_date : dt2 h2 s2=U 0.
Proof. pose proof (low49 0 ltac:(lia)) as A. exact (eq_sym (proj1 (split_date (U 0) ltac:(lia)))). Qed.
Lemma row_date j : j<=M -> dt hf sf j=U (S j).
Proof. intro J. pose proof (low49 (S j) ltac:(lia)) as A. exact (eq_sym (proj1 (split_date (U (S j)) ltac:(lia)))). Qed.
Lemma row_dead j : Mf h2 hf j=D (S j). Proof. destruct j as [|j];reflexivity. Qed.
Lemma top_index : hf M=10.
Proof. unfold hf. replace (S M) with (k-5) by lia. destruct Tp as (_ & _ & _ & _ & E & _). rewrite E. reflexivity. Qed.
Lemma hf_two : 8*k+400<=h2 /\ 8*k+400<=hf 0.
Proof.
 pose proof (Fl_room (k-7) ltac:(lia)) as R. replace (k-7+7) with k in R by lia. split.
 - pose proof (Lo_top 0 ltac:(lia)) as A. pose proof (lin3xw3_top.third_mono _ _ A) as B. replace (k-5-0) with (S (S (k-7))) in B by lia. rewrite Fl_third in B. cbn [Fl] in B. unfold h2. lia.
 - pose proof (Lo_top 1 ltac:(lia)) as A. pose proof (lin3xw3_top.third_mono _ _ A) as B. replace (k-5-1) with (S (k-7)) in B by lia. rewrite Fl_third in B. unfold hf. lia.
Qed.

End Shape.
End lin3yb1_date.

Module lin3yb7_date.
(* The last listed row, with no premise on the dates. k >= 9, the top dates (lin3yb1_date.topDatesL).
   tied_at k m j : row j has its date at its deadline. last_untied : an index c with every row above it tied; c = 0 or row c+1 is not tied. ties_from :
   any c <= M-2 with every row above it tied gives lin3ex6u_y01h_orbit.rowTies. cut_above : the index one above the last untied row: the tied row above a
   carrying one is listed. cut_free : the index for the stack theorems. *)
Import lin3yb1_date.
Local Notation rowTies := lin3ex6u_y01h_orbit.rowTies.
Definition tied_at (k m j:nat) : Prop := lU k m j=lM k m j.
Section Cut.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Local Notation M := (k-6).
Local Notation hf := (hf k m).
Local Notation sf := (sf k m).
Hypothesis K : 9<=k.
Hypothesis Tp : topDatesL k m.
Theorem ties_from c : c<=M-2 -> (forall j,c<j<=M -> tied_at k m (S j)) -> rowTies M c hf sf.
Proof.
 intros C T0. assert (Tie:forall j,c<=j<M -> hf j=dt hf sf (S j)).
 { intros j J. rewrite (row_date k m K Tp (S j) ltac:(lia)). symmetry. exact (T0 (S j) ltac:(lia)). }
 split;[exact Tie|]. split;[exact (top_index k m K Tp)|].
 pose proof Tp as (E7 & _ & E6 & _). assert (H2:hf (M-2)=207) by (unfold lin3yb1_date.hf;replace (S (M-2)) with (k-7) by (clear - K;lia);rewrite E7;reflexivity).
 assert (G:forall e,c+(e+2)<=M -> 13*4^(e+2)-3<hf (M-(e+2))).
 { induction e as [|e IHe];intro E1;[change (0+2) with 2;rewrite H2;change (13*4^2-3) with 205;lia|].
   specialize (IHe ltac:(lia)). pose proof (Tie (M-(S e+2)) ltac:(lia)) as X. replace (S (M-(S e+2))) with (M-(e+2)) in X by lia.
   unfold lin3ex6u_y01h_rows.dt,lin3e565_seed.thirdDate in X. rewrite X. change (S e+2) with (S (e+2)). rewrite Nat.pow_succ_r'. generalize dependent (4^(e+2)). intros. lia. }
 specialize (G (M-c-2) ltac:(lia)). replace (M-c-2+2) with (M-c) in G by lia. replace (M-(M-c)) with c in G by lia. exact G.
Qed.
Theorem last_untied a : a<=M -> exists c,c<=a /\ (c=0 \/ ~tied_at k m (S c)) /\ forall j,c<j<=a -> tied_at k m (S j).
Proof.
 induction a as [|a IH];intro A.
 - exists 0. split;[lia|]. split;[left;reflexivity|]. intros. lia.
 - destruct (Nat.eq_dec (U (S (S a))) (D (S (S a)))) as [B|B].
   + destruct (IH ltac:(lia)) as (c & C1 & C2 & C3). exists c. split;[lia|]. split;[exact C2|]. intros j J. destruct (Nat.eq_dec j (S a)) as [->|N];[exact B|apply C3;lia].
   + exists (S a). split;[lia|]. split;[right;exact B|]. intros. lia.
Qed.
Theorem cut_free : exists c,c<=M-2 /\ (c=0 \/ ~tied_at k m (S c)) /\ (forall j,c<j<=M -> tied_at k m (S j)) /\ rowTies M c hf sf.
Proof.
 destruct (last_untied M (le_n _)) as (c & C1 & C2 & C3).
 assert (C:c<=M-2).
 { destruct C2 as [->|C2];[lia|]. pose proof Tp as (E7 & M7 & E6 & M6 & E5 & M5). unfold tied_at in C2.
   destruct (Nat.eq_dec c M) as [->|N1];[exfalso;apply C2;replace (S M) with (k-5) by (clear - K;lia);congruence|].
   destruct (Nat.eq_dec c (M-1)) as [->|N2];[exfalso;apply C2;replace (S (M-1)) with (k-6) by lia;congruence|]. lia. }
 exists c. split;[exact C|]. split;[exact C2|]. split;[exact C3|]. exact (ties_from c C C3).
Qed.
Theorem cut_index_free : exists c,c<M /\ rowTies M c hf sf.
Proof. destruct cut_free as (c & C & _ & _ & T). exists c. split;[lia|exact T]. Qed.
(* the same, one row higher: every row from c+1 up is tied, so the row above any untied row is listed *)
Theorem cut_above : exists c,c<M /\ (forall j,c<=j<=M -> tied_at k m (S j)) /\ rowTies M c hf sf.
Proof.
 destruct cut_free as (c & C1 & C2 & C3 & _). pose proof Tp as (E7 & M7 & E6 & M6 & E5 & M5).
 assert (C:c<=M-3).
 { destruct (Nat.eq_dec c (M-2)) as [->|N];[|lia]. destruct C2 as [C2|C2];[lia|]. exfalso. apply C2. unfold tied_at. replace (S (M-2)) with (k-7) by (clear - K;lia). congruence. }
 exists (S c). split;[lia|]. split;[intros j J;apply C3;lia|]. apply ties_from;[lia|]. intros j J. apply C3. lia.
Qed.
End Cut.
End lin3yb7_date.
