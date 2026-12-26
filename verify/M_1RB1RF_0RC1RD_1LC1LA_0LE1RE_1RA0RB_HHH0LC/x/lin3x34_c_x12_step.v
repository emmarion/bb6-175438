From L3 Require lin3e15_ucls lin3e20_zone lin3e267_class lin3e270_range lin3e27_geo lin3e288_reserve lin3e302_positive lin3e302_pure lin3e305_room lin3e34_tr lin3e35_kap lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_w4 lin3e40_x lin3e415_join lin3e41_tow lin3e42_fast lin3e525_tick lin3e570_ready lin3e570_row lin3e581_range lin3e93_sweep lin3e9_inv lin3h32_line lin3h36_four lin3h41_class lin3h41_four lin3h41_mass lin3h41_ok lin3h42_nine lin3h51_adm lin3h54_rect lin3h77_price lin3x17_row lin3x34_c_h42_mass lin3x34_c_h42_nine lin3x34_c_h42_rect lin3x34_c_h50_bridge lin3x34_c_h52_entry lin3x34_c_i35_chain lin3x34_cap lin3x34_wide.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e39_inst lin3e20_zone lin3e9_inv lin3e34_tr lin3e27_geo lin3e525_tick lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e270_range lin3h41_class lin3h41_mass lin3h41_ok lin3h36_four lin3h41_four lin3h42_nine lin3h51_adm lin3h54_rect.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowList := lin3e570_row.rowList.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation okG := lin3h32_line.okG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation factor := lin3e302_pure.factor.
Local Notation lamNext := lin3e27_geo.lamNext.
Local Notation childH := lin3e581_range.childH.
Local Notation ucb3 := lin3e39_ncfz.ucb3.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation vL := lin3e27_geo.vL.
From L3 Require Import lin3h77_price.
Local Open Scope Z_scope.
Theorem next_test0 ka i cl h kc jc kk a b w W x U K u rs G U1 K1 B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l u (length rs-1)*W) in
 (6<=ka)%nat -> (2<=i<=199)%nat -> rowRect e W x U K -> (K<=U)%nat ->
 1<=B1 -> (K1<=U1)%nat -> 2^39*(l^7*(cfL (lamNext l) U1 K1*(cfL l u (length rs-1)*W)))*B1<=4^Z.of_nat P ->
 (mZ (span ka (S i)) | 15*W) -> (mZ (childH ka (S i)) | 15*W) ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*U1+8<=U)%nat -> (length rs+2*U1+4<=K)%nat -> rich P G ->
 readyGap e (rs,G,None,None) ->
 rowRect e1 W1 (xinR e x u rs G) U1 K1 /\
 B1*(cfL (dlam e1) U1 K1*W1)<=2*dlam e1*4^Z.of_nat (dP e1).
Proof.
 intros e e1 P l W1 Hka I RG HKU B1p HK1 Sl DW DWc L Hn HU HK Ri G0.
 assert (K3:(3<=ka)%nat) by lia.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 destruct (lin3x34_cap.widths_wide ka (S i) Hka ltac:(lia)) as (Wa & Wb). unfold childH in Wa,Wb.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 set (x1:=xinR e x u rs G) in *.
 assert (Hin1:forall m, (m<=U1)%nat -> lin3h32_line.massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)).
 { intros m Hm. exact (lin3x34_c_h42_mass.input_lawQ e W x U K RG e1 u rs G m EL EK L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x1 0%nat).
 { assert (Y2:0<=dkap e) by exact (lin3e305_room.kap_all ka (S i) K3).
   assert (Lo1:1<=dlo e) by (change (1<=Z.of_N (RloG cl (lin3e38_lvl.PL ka (S (S i)))));unfold lin3e15_ucls.RloG;lia).
   exact (lin3x34_c_h42_nine.born_floor e W x U K u rs G RG Y2 Lo1 L Hn ltac:(lia) ltac:(lia) Ri G0). }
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
 assert (TT:forall c1, 0<=c1<=cfL (dlam e1) U1 K1 -> 2^39*(l^7*(c1*V0))*B1<=4^Z.of_nat P).
 { intros c1 Hc. rewrite ?EL in Hc. refine (Z.le_trans _ _ _ _ Sl). apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_l;[lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. apply Z.mul_le_mono_nonneg_r;[exact V00|exact (proj2 Hc)]. }
 assert (OKr:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> lin3h32_line.massG e1 W1 (cfL (dlam e1) u1 k1) v -> okG e1 v).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (dlam e1) u1 k1 L1) as C5.
   pose proof (lin3h42_nine.cf_rect (dlam e1) u1 k1 U1 K1 L1 Hk Hu Hkk HK1) as C5t.
   set (c5:=cfL (dlam e1) u1 k1) in *.
   apply (proj1 (lin3x34_wide.tower_valueP ka i cl h kc jc kk a b w (c5*V0) V0 v (x1 0%nat) B1 Hka I B1p
     ltac:(unfold V0;
       replace (factor (dP (descriptor ka i cl h kc jc kk)) (dlam (descriptor ka i cl h kc jc kk))*(c5*(cfL l u (length rs-1)*W)))
         with (factor P l*c5*(cfL l u (length rs-1)*W)) by (unfold P,l,e;ring);
       replace (15*(factor P l*c5*(cfL l u (length rs-1)*W))) with (15*((factor P l*c5)*(cfL l u (length rs-1)*W))) by ring;
       exact (lin3h54_rect.div_up _ _ _ _ DW))
     ltac:(split;[exact V00|clear - C5 V00;nia])
     (TT c5 ltac:(lia))
     ltac:(unfold lin3h32_line.massG in M;change (vL (dlam e1) (dkap e1) v=factor P l*(c5*V0));rewrite M;unfold W1;ring)
     M0 Lo0)). }
 split.
 - assert (DW1:(mZ (childH ka (S i)) | 15*W1)) by (unfold W1;exact (lin3h54_rect.div_up _ _ _ _ DWc)).
   apply (lin3x34_c_h42_rect.rect_of e1 W1 x1 0%nat U1 K1);[|exact Hin1|exact OKr].
   apply (lin3x34_cap.aligned_wide ka (S i) ucb3 (span ka (S i)) a b w W1 x1 0%nat Hka ltac:(lia)).
   + exact DW1.
   + exact (lin3x34_cap.tower_wide ka (S i) a b w Hka ltac:(lia)).
   + exact (regA_PL ka (S (S (S i))) K3).
   + change (4<=dP e1)%nat. rewrite EP. unfold Pnx. lia.
   + exact L1.
   + exact W10.
   + intros u0 Hu0. apply Hin1. lia.
   + intros u1 k1 v Hk Hu M. exact (OKr u1 k1 v Hk ltac:(lia) ltac:(lia) M).
 - pose proof (lin3h32_line.cf_pos (dlam e1) U1 K1 L1) as C5.
   set (c5:=cfL (dlam e1) U1 K1) in *.
   assert (CV:0<=c5*V0) by (apply Z.mul_nonneg_nonneg;lia).
   pose proof (factor_small P l (c5*V0) B1 L2 CV B1p (TT c5 ltac:(lia))) as Fs.
   rewrite EP,pnx_pow,EL. fold P.
   assert (FP:0<factor P l) by (apply lin3e302_positive.factor_pos;exact L2).
   apply (corner_up (lamNext l) (4^Z.of_nat P) B1 (c5*W1) (lin3e27_geo.lamNext_ge l L2) ltac:(apply Z.pow_nonneg;lia) B1p).
   + apply Z.mul_nonneg_nonneg;lia.
   + unfold W1. replace (c5*(factor P l*V0)) with (factor P l*(c5*V0)) by ring. exact Fs.
Qed.
Theorem four_testL ka w a b w' c0 x U3 K3 u rs G U5 K5 B1 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) u (length rs-1)*W) in
 (9<=ka<=166)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lam2^8 | c0) ->
 1<=B1 -> (K5<=U5)%nat -> 2^39*(lamT 2^7*(cfL (lamT 3) U5 K5*(cfL (lamT 2) u (length rs-1)*W)))*B1<=4^Z.of_nat P ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3 /\ length rs+2<=u)%nat -> (u+4*U5+8<=U3)%nat -> (length rs+2*U5+4<=K3)%nat ->
 rich P G -> readyGap e (rs,G,None,None) ->
 rowRect e5 W5 (xinR e x u rs G) U5 K5 /\
 B1*(cfL (lamT 3) U5 K5*W5)<=2*lamT 3*4^Z.of_nat (dP e5).
Proof.
 intros e e5 P W W5 K RG HKU C0 D0 B1p HK5 Sl L Hn HU3 HK3 Ri G0. destruct Hn as (Hn1 & Hn2 & Dn). pose proof (conj Hn1 Hn2) as Hn.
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
 { intros m Hm. exact (lin3x34_c_h42_mass.input_lawQ e W x U3 K3 RG e5 u rs G m EL EK L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x5 0%nat).
 { exact (lin3x34_c_h42_nine.born_floor e W x U3 K3 u rs G RG (lin3e305_room.kap_all ka 2 K3')
      ltac:(change (dlo e) with (lin3e40_w4.lo4K ka);unfold lin3e40_w4.lo4K,lin3e15_ucls.RloG;lia)
      L Hn ltac:(lia) ltac:(lia) Ri G0). }
 pose proof (lin3h32_line.cf_pos (lamT 2) u (length rs-1) L2) as CF.
 assert (Dc:(lamT 2^3 | cfL (lamT 2) u (length rs-1))) by (apply lin3x34_cap.deep_cf;lia).
 set (cf:=cfL (lamT 2) u (length rs-1)) in *.
 pose proof (lin3e302_positive.factor_pos P (lamT 2) ltac:(lia)) as FP.
 assert (V00:0<=cf*W) by (apply Z.mul_nonneg_nonneg;lia).
 assert (W50:0<=W5) by (unfold W5;apply Z.mul_nonneg_nonneg;lia).
 set (v0:=x5 0%nat) in *.
 assert (M0:vL (dlam e5) (dkap e5) v0=factor P (lamT 2)*(cf*W)).
 { pose proof (Hin5 0%nat ltac:(lia)) as M0. fold v0 in M0. unfold lin3h32_line.massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 destruct (lin3x34_cap.widths_wide ka 2 K6 ltac:(lia)) as (W1 & W2).
 assert (Wd:(2*S (ka+11)<=PbK ka)%nat) by (unfold lin3e581_range.childH,lin3e270_range.span in W1;lia).
 assert (TT:forall c1, 0<=c1<=cfL (lamT 3) U5 K5 -> 2^39*(lamT 2^7*(c1*(cf*W)))*B1<=4^Z.of_nat P).
 { intros c1 Hc. rewrite ?EL in Hc. refine (Z.le_trans _ _ _ _ Sl). apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_l;[lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. apply Z.mul_le_mono_nonneg_r;[exact V00|exact (proj2 Hc)]. }
 assert (OK:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> lin3h32_line.massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   okG e5 v).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (dlam e5) u1 k1 ltac:(rewrite El5;exact L3)) as C5.
   assert (C5t:cfL (dlam e5) u1 k1<=cfL (lamT 3) U5 K5).
   { rewrite El5. exact (lin3h42_nine.cf_rect (lamT 3) u1 k1 U5 K5 L3 Hk Hu Hkk HK5). }
   set (c5:=cfL (dlam e5) u1 k1) in *.
   apply (proj1 (lin3h41_ok.next_ok e e5 (c5*(cf*W)) (cf*W) v v0 B1 (lin3e267_class.fifth_ok ka a b w' K3') eq_refl eq_refl EP EL EK eq_refl
     (lin3e415_join.fifth_low P (proj1 R)) R ltac:(rewrite El4;(clear - D0 Dc L2 cf; lia)) Y3 B1p
     ltac:(unfold lin3h32_line.massG in M;rewrite M;unfold W5;apply lin3h41_four.alg6)
     M0 ltac:(split;[exact V00|(clear - C5 CF D0 Dc ER FP HW K K6 L2 P V00 W c5 cf e5; nia)]) Lo0 ltac:(rewrite El4;exact (TT c5 ltac:((clear - C5 C5t D0 Dc c5 cf; lia))))
     (lin3h41_class.upper_class ka 2 lin3e40_x.ucf3A (ka+11) a b w' (ka+11) W5 c5 v K3' Wd
       (lin3x34_cap.unit_four ka (ka+11) _ cf c0 K6 ltac:((clear - D0 Dc K cf; lia)) D0 Dc) M))). }
 split.
 - apply (lin3x34_c_h42_rect.rect_of e5 W5 x5 0%nat U5 K5);[|exact Hin5|exact OK].
   apply (lin3x34_cap.aligned_wide ka 2 lin3e40_x.ucf3A (ka+11) a b w' W5 x5 0%nat K6 ltac:(lia)).
   + apply (lin3x34_cap.unit_four ka _ _ cf c0 K6);[unfold lin3e581_range.childH,lin3e270_range.span;lia|exact D0|exact Dc].
   + exact (lin3e267_class.fifth_ok ka a b w' K3').
   + exact (regA_PL ka 4 K3').
   + change (4<=dP e5)%nat. rewrite EP. unfold Pnx. lia.
   + change (4<=dlam e5). rewrite El5. exact L3.
   + exact W50.
   + intros u0 Hu0. apply Hin5. lia.
   + intros u1 k1 v Hk Hu M. exact (OK u1 k1 v Hk ltac:(lia) ltac:(lia) M).
 - pose proof (lin3h32_line.cf_pos (lamT 3) U5 K5 L3) as C5.
   set (c5:=cfL (lamT 3) U5 K5) in *.
   assert (CV:0<=c5*(cf*W)) by (apply Z.mul_nonneg_nonneg;lia).
   pose proof (factor_small P (lamT 2) (c5*(cf*W)) B1 ltac:(lia) CV B1p (TT c5 ltac:(lia))) as Fs.
   rewrite EP,pnx_pow. fold P. change (lamT 3) with (lamNext (lamT 2)).
   apply (corner_up (lamNext (lamT 2)) (4^Z.of_nat P) B1 (c5*W5) (lin3e27_geo.lamNext_ge (lamT 2) ltac:(lia)) ltac:(apply Z.pow_nonneg;lia) B1p).
   + apply Z.mul_nonneg_nonneg;lia.
   + unfold W5. replace (c5*(factor P (lamT 2)*(cf*W))) with (factor P (lamT 2)*(c5*(cf*W))) by ring. exact Fs.
Qed.
Theorem next_testX ka i cl h kc jc kk a b w W x U K U1 K1 B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=199)%nat -> rowRect e W x U K -> (K<=U)%nat ->
 1<=B1 -> (K1<=U1)%nat -> 2^39*(l^7*(cfL (lamNext l) U1 K1*(cfL l 4 1*W)))*B1<=4^Z.of_nat P ->
 (mZ (span ka (S i)) | 15*W) -> (mZ (childH ka (S i)) | 15*W) ->
 (16<=U)%nat -> (12+4*U1<=U)%nat -> (6+2*U1<=K)%nat ->
 rowRect e1 W1 (childClock e (x 0%nat)) U1 K1 /\
 B1*(cfL (dlam e1) U1 K1*W1)<=2*dlam e1*4^Z.of_nat (dP e1).
Proof.
 intros e e1 P l W1 K6 I R HKU HB1 HK1 Sl D1 D2 H16 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3x34_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (next_test0 ka i cl h kc jc kk a b w W x U K 4 (rowList e (x 0%nat) 5) G U1 K1 B1) as T.
 cbv zeta in T. fold e e1 P l in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W1 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 destruct (T K6 I R HKU HB1 HK1 Sl D1 D2 (lin3x34_c_h50_bridge.ladder_list e W x U K R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as (R1 & C1).
 split;[|exact C1].
 assert (Ch:lin3e41_tow.ChD e e1).
 { destruct (lin3x34_cap.widths_wide ka (S i) K6 ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w ltac:(lia) ltac:(lia)). }
 apply (lin3x34_c_i35_chain.rect_clock e e1 W1 _ (x 0%nat) U1 K1 Ch R1).
 exact (lin3x34_c_h52_entry.xin_clock e W x U K R 0%nat 0%nat G ltac:(lia) ltac:(lia)).
Qed.
Theorem four_testX ka w a b w' c0 x U3 K3 U5 K5 B1 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka<=166)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lam2^8 | c0) ->
 1<=B1 -> (K5<=U5)%nat -> 2^39*(lamT 2^7*(cfL (lamT 3) U5 K5*(cfL (lamT 2) 4 1*W)))*B1<=4^Z.of_nat P ->
 (16<=U3)%nat -> (12+4*U5<=U3)%nat -> (6+2*U5<=K3)%nat ->
 rowRect e5 W5 (childClock e (x 0%nat)) U5 K5 /\
 B1*(cfL (lamT 3) U5 K5*W5)<=2*lamT 3*4^Z.of_nat (dP e5).
Proof.
 intros e e5 P W W5 K R HKU C0 D0 HB1 HK5 Sl H16 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3x34_c_h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (four_testL ka w a b w' c0 x U3 K3 4 (rowList e (x 0%nat) 5) G U5 K5 B1) as T.
 cbv zeta in T. fold e e5 P W in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W5 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 destruct (T K R HKU C0 D0 HB1 HK5 Sl (lin3x34_c_h50_bridge.ladder_list e W x U3 K3 R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as (R1 & C1).
 split;[|exact C1].
 assert (Ch:lin3e41_tow.ChD e e5) by exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' ltac:(lia)).
 apply (lin3x34_c_i35_chain.rect_clock e e5 W5 _ (x 0%nat) U5 K5 Ch R1).
 exact (lin3x34_c_h52_entry.xin_clock e W x U3 K3 R 0%nat 0%nat G ltac:(lia) ltac:(lia)).
Qed.
