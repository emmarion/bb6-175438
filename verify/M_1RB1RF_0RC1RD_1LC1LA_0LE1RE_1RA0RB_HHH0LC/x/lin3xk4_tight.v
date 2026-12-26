(* lin3xk4_tight: the rectangle of row four and of every row above it from the row's PRICE THRESHOLD (as row three has it), not from the corner number 2^39 l^7 ..:
   the top end of the window is exactly what the threshold says, the low end is the birth floor.  Copied from lin3ex6u_c_x12_step.v by work/lin3xk4/gen1.py; only the proof of the window (OK / OKr) is new. *)
From L3 Require lin3h75_stop lin3e38_lvk lin3e302_positive lin3e304_many lin3e305_room lin3e40_w4 lin3e40_x lin3e415_join lin3e555_order lin3e570_ready lin3e570_row lin3ex6_next lin3ex6_rect lin3ex6_wave lin3ex6u_c_h42_mass lin3ex6u_c_h42_nine lin3ex6u_c_h50_bridge lin3ex6u_c_h52_entry lin3ex6u_c_i35_chain lin3h68_price lin3h70_third lin3x17_row lin3x34_cap.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3h30_ladder lin3e549_gate lin3e39_inst lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_line.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_mass lin3h36_four lin3h41_four lin3h42_nine lin3h51_adm.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Local Notation TBL ka := (lin3h70_third.thirdBaseL true ka).
Local Notation seedL ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation rowList := lin3e570_row.rowList.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation PL := lin3e38_lvl.PL.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation okG := lin3h32_line.okG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation factor := lin3e302_pure.factor.
Local Notation lamNext := lin3e27_geo.lamNext.
Local Notation muL := lin3e27_geo.muL.
Local Notation childH := lin3e581_range.childH.
Local Notation ucb3 := lin3e39_ncfz.ucb3.
Local Notation residue := lin3e267_law.residue.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation vL := lin3e27_geo.vL.
From L3 Require Import lin3h77_price.
Local Open Scope Z_scope.
(* the lower end of a tower row's window lies under its birth floor *)
Lemma low_end ka i : (3<=ka)%nat -> Z.of_N (lin3e15_ucls.RloG ucb3 (PL ka (S (S (S i)))))<=4^Z.of_nat (PL ka (S (S i))).
Proof.
 intro K3. pose proof (regA_PL ka (S (S i)) K3) as R. change (PL ka (S (S (S i)))) with (lin3e20_zone.Pnx (PL ka (S (S i)))).
 destruct R as ((Bd & _) & _). generalize dependent (PL ka (S (S i))). intros P Bd.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)) as PL4. unfold lin3e15_ucls.RloG,lin3e20_zone.Pnx. change (lin3e15_ucls.ub ucb3) with 3%N. clear - Bd PL4. lia.
Qed.
(* both ends of the window from the mass: v0 = the row's birth, c1 >= 1; the top end is the price threshold *)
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
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 set (x1:=xinR e x u rs G) in *.
 assert (Hin1:forall m, (m<=U1)%nat -> lin3h32_line.massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)).
 { intros m Hm. exact (lin3ex6u_c_h42_mass.input_lawQ e W x U K RG e1 u rs G m EL EK L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x1 0%nat).
 { assert (Y2:0<=dkap e) by exact (lin3e305_room.kap_all ka (S i) K3).
   assert (Lo1:1<=dlo e) by (change (1<=Z.of_N (RloG cl (lin3e38_lvl.PL ka (S (S i)))));unfold lin3e15_ucls.RloG;lia).
   exact (lin3ex6u_c_h42_nine.born_floor e W x U K u rs G RG Y2 Lo1 L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Hl4:4<=l) by exact Hl.
 pose proof (lin3h32_line.cf_pos l u (length rs-1) Hl4) as Cb0.
 set (V0:=cfL l u (length rs-1)*W) in *.
 assert (V00:0<=V0) by (apply Z.mul_nonneg_nonneg;[lia|exact HW]).
 assert (M0:vL (dlam e1) (dkap e1) (x1 0%nat)=factor P l*V0).
 { pose proof (Hin1 0%nat ltac:(lia)) as M0. unfold lin3h32_line.massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 assert (L1:4<=dlam e1) by (change (4<=lamT (S (S i)));pose proof (lin3h41_four.lam_low (S (S i)));lia).
 assert (L2:2<=l) by lia.
 assert (W10:0<=W1).
 { unfold W1. apply Z.mul_nonneg_nonneg;[|exact V00].
   pose proof (lin3e302_positive.factor_pos P l ltac:(lia)). lia. }
 assert (OKr:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> lin3h32_line.massG e1 W1 (cfL (dlam e1) u1 k1) v -> dlo e1<=v<=dM e1).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (dlam e1) u1 k1 L1) as C5.
   pose proof (lin3h42_nine.cf_rect (dlam e1) u1 k1 U1 K1 L1 Hk Hu Hkk HK1) as C5t.
   exact (window (dlam e1) (dkap e1) (dlo e1) (dM e1) W1 v (x1 0%nat) (cfL (dlam e1) u1 k1) U1 K1 L1 W10 HK1 (conj C5 C5t) M0 M (Z.le_trans _ _ _ (low_end ka i K3) Lo0) Pt). }
 exact (lin3ex6_rect.carried_rect ka (S i) ucb3 (span ka (S i)) a b w W1 x1 U1 K1 Hka ltac:(lia) (or_intror (conj (le_n_S _ _ (proj1 I)) eq_refl)) DW
  (lin3ex6_next.tower_wide ka (S i) a b w Hka ltac:(lia)) W10 Hin1 ltac:(intros u1 k1 v Hk Hu Hkk M;exact (OKr u1 k1 v ltac:(clear - Hk;lia) Hu Hkk M))).
Qed.
Theorem four_tightL ka w a b w' c0 x U3 K3 u rs G U5 K5 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) u (length rs-1)*W) in
 (9<=ka<=ka)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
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
 { intros m Hm. exact (lin3ex6u_c_h42_mass.input_lawQ e W x U3 K3 RG e5 u rs G m EL EK L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x5 0%nat).
 { exact (lin3ex6u_c_h42_nine.born_floor e W x U3 K3 u rs G RG (lin3e305_room.kap_all ka 2 K3')
      ltac:(change (dlo e) with (lin3e40_w4.lo4K ka);unfold lin3e40_w4.lo4K,lin3e15_ucls.RloG;lia)
      L Hn ltac:(lia) ltac:(lia) Ri G0). }
 pose proof (lin3h32_line.cf_pos (lamT 2) u (length rs-1) L2) as CF.
 assert (D1:lin3ex6_wave.carried ka 2 W5) by exact (lin3ex6_wave.carried_four ka c0 u (length rs-1) K6 D0 ltac:(lia) ltac:(lia)). clear D0. rename D1 into D0.
 set (cf:=cfL (lamT 2) u (length rs-1)) in *.
 pose proof (lin3e302_positive.factor_pos P (lamT 2) ltac:(lia)) as FP.
 assert (V00:0<=cf*W) by (apply Z.mul_nonneg_nonneg;lia).
 assert (W50:0<=W5) by (unfold W5;apply Z.mul_nonneg_nonneg;lia).
 set (v0:=x5 0%nat) in *.
 assert (M0:vL (dlam e5) (dkap e5) v0=factor P (lamT 2)*(cf*W)).
 { pose proof (Hin5 0%nat ltac:(lia)) as M0. fold v0 in M0. unfold lin3h32_line.massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 destruct (lin3ex6_next.widths_wide ka 2 K6 ltac:(lia)) as (W1 & W2).
 assert (Wd:(2*S (ka+11)<=PbK ka)%nat) by (unfold lin3e581_range.childH,lin3e270_range.span in W1;lia).
 assert (OK:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> lin3h32_line.massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   dlo e5<=v<=dM e5).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (lamT 3) u1 k1 L3) as C5.
   pose proof (lin3h42_nine.cf_rect (lamT 3) u1 k1 U5 K5 L3 Hk Hu Hkk HK5) as C5t.
   exact (window (lamT 3) (kapT ka 3) (dlo e5) (dM e5) W5 v v0 (cfL (lamT 3) u1 k1) U5 K5 L3 W50 HK5 (conj C5 C5t) M0 M
     (Z.le_trans _ _ _ (lin3e415_join.fifth_low P (proj1 R)) Lo0) Pt). }
 exact (lin3ex6_rect.carried_rect ka 2 lin3e40_x.ucf3A (ka+11) a b w' W5 x5 U5 K5 K6 ltac:(lia) (or_introl (conj eq_refl eq_refl)) D0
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
 pose proof (T K6 I R HKU HK1 Sl D1 (lin3ex6u_c_h50_bridge.ladder_list e W x U K R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as R1.
 assert (Ch:lin3e41_tow.ChD e e1).
 { destruct (lin3ex6_next.widths_wide ka (S i) K6 ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w ltac:(lia) ltac:(lia)). }
 apply (lin3ex6u_c_i35_chain.rect_clock e e1 W1 _ (x 0%nat) U1 K1 Ch R1).
 exact (lin3ex6u_c_h52_entry.xin_clock e W x U K R 0%nat 0%nat G ltac:(lia) ltac:(lia)).
Qed.
Theorem four_tightX ka w a b w' c0 x U3 K3 U5 K5 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka<=ka)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lin3x34_cap.deepUnit c0) ->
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
 pose proof (T K R HKU C0 D0 HK5 Sl (lin3ex6u_c_h50_bridge.ladder_list e W x U3 K3 R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as R1.
 assert (Ch:lin3e41_tow.ChD e e5) by exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' ltac:(lia)).
 apply (lin3ex6u_c_i35_chain.rect_clock e e5 W5 _ (x 0%nat) U5 K5 Ch R1).
 exact (lin3ex6u_c_h52_entry.xin_clock e W x U3 K3 R 0%nat 0%nat G ltac:(lia) ltac:(lia)).
Qed.
