From L3 Require lin3e272_lift lin3e304_many lin3e305_room lin3e549_bounds lin3e549_curve lin3e549_second lin3e555_order lin3e566_law lin3e566_weight lin3e570_ready lin3e570_row lin3e598_scale lin3e698_third lin3h50_bridge lin3h52_entry lin3h68_price lin3h68_root lin3h70_link lin3h70_third lin3h75_stop lin3h77_price lin3h87_two.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e40_l3 lin3e39_inst lin3e9_inv lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e549_weight lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3e15_ucls lin3e39_ncfz lin3h32_band lin3h32_line.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_class lin3h41_mass lin3h32_rows lin3h36_four lin3e549_weight lin3h42_rect lin3h42_mass lin3h42_nine lin3h42_four lin3h51_adm.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_rect lin3h53_three lin3i31_cert lin3i34_ten lin3i35_chain.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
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
Lemma test_alg (m lu lk luk V th:Z) : lu=lk*luk -> 0<lk -> m*luk*V<th -> m*(lu*V)<lk*th.
Proof. intros E P H. subst lu. replace (m*(lk*luk*V)) with (lk*(m*luk*V)) by ring. apply Z.mul_lt_mono_pos_l;assumption. Qed.
Lemma price_gain l th V (U K:nat) : 1<=l -> (K<=U)%nat -> gainAt l U K*V<th -> priceTest l th (l^Z.of_nat U*V) K.
Proof.
 intros L HK H. unfold priceTest. unfold gainAt in H.
 apply (test_alg _ _ _ (l^Z.of_nat (U-K)));[| apply Z.pow_pos_nonneg;lia|exact H].
 rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma gain_nn l U K : 1<=l -> 0<=gainAt l U K.
Proof. intro L. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia. Qed.
Lemma below_alg (g p V f R T:Z) : 0<=g -> g<=p -> 0<V -> 1<=f -> 16*p*(f*V)<=R -> R<16*T -> g*V<T.
Proof.
 intros G0 GP V0 F M T0.
 assert (A:g*V<=p*V) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:p*V<=p*(f*V)) by (apply Z.mul_le_mono_nonneg_l;nia). nia.
Qed.
Theorem two_test k (U K:nat) x : (7<=k)%nat -> (K<=U)%nat -> 0<=x -> 4+x+(587+2*Z.of_nat k)<=pK k ->
 gainAt lam3 U K<=2^x -> priceTest lam3 (threshold k 1) (lam3^Z.of_nat U*BL k) K.
Proof.
 intros Hk HK X H G. pose proof lin3h36_four.lam3_sixteen as L3.
 apply price_gain;[lia|exact HK|].
 pose proof (lin3e698_third.base_margin k x Hk X H) as M.
 rewrite (Z.pow_add_r 2 4 x) in M by lia. change (2^4) with 16 in M.
 rewrite (lin3h68_price.base_scale true k ltac:(lia)) in M.
 pose proof (lin3e305_room.threshold_room k 1 ltac:(lia)) as T.
 exact (below_alg _ _ _ _ _ _ (gain_nn lam3 U K ltac:(lia)) G (lin3h68_price.base_positiveL true k ltac:(lia))
   (proj1 (lin3h68_root.factor_range true)) M T).
Qed.
Theorem three_test k (U K:nat) x : (7<=k)%nat -> (K<=U)%nat -> 0<=x -> x+2479+2*Z.of_nat k<=pK k ->
 gainAt (lamT 2) U K<=2^x -> priceTest (lamT 2) (threshold k 2) (lamT 2^Z.of_nat U*TBL k) K.
Proof.
 intros Hk HK X H G. pose proof lin3h42_four.lam4_sixteen as L4.
 apply price_gain;[lia|exact HK|].
 assert (M:2^(4+x)*lin3e566_law.thirdBase k<=lin3e305_room.row_scale k 2).
 { refine (lin3e598_scale.child_scale k 1 (4+x) (lin3e549_second.basePrice k)
     (Z.lt_le_incl _ _ (lin3e549_curve.base_positive k ltac:(lia))) ltac:(lia) _).
   change (2^(4+x+1884+4)*lin3e549_second.basePrice k<=lin3e305_room.row_scale k 1).
   replace (4+x+1884+4) with (4+(x+1888)) by ring. apply lin3e698_third.base_margin;lia. }
 rewrite (Z.pow_add_r 2 4 x) in M by lia. change (2^4) with 16 in M.
 rewrite (lin3h70_third.third_scaleL true k ltac:(lia)) in M.
 pose proof (lin3e305_room.threshold_room k 2 ltac:(lia)) as T.
 exact (below_alg _ _ _ _ _ _ (gain_nn (lamT 2) U K ltac:(lia)) G (lin3h70_third.third_positiveL true k Hk)
   (proj1 (lin3h68_root.factor_range true)) M T).
Qed.
Lemma clock_coef ka (m:nat) :
 factor (upstairs ka) lam3*(factor (upperP ka) lam2*(lamT 2^Z.of_nat m*lin3h30_ladder.coefAt 4 1*seedL ka))=
 lamT 2^Z.of_nat m*TBL ka.
Proof.
 unfold lin3h70_third.thirdBaseL,lin3e566_weight.childWeight,lin3h68_price.basePriceL,lin3h68_root.startMassL,lin3h30_ladder.coefAt.
 change (4-1)%nat with 3%nat. rewrite (lin3h70_link.wt_power 3).
 change (Z.of_nat 1) with 1. change (Z.of_nat 3) with 3.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0%nat)) (factor (upstairs ka) lam3) (factor (upperP ka) lam2)
  (lamT 2^Z.of_nat m) (muL lam2) (muL lam3).
 generalize lam3 lam2. intros. ring.
Qed.
Lemma alg_u (cf F ml s:Z) : cf*(F*(ml*s))=F*((cf*ml)*s).
Proof. ring. Qed.
Theorem two_rectU ka j U K : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j ->
 (forall u, (u<=U)%nat -> RL ka (lin3e549_bounds.callDate u)) -> (K<=U)%nat ->
 priceTest lam3 (threshold ka 1) (lam3^Z.of_nat U*BL ka) K ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U K.
Proof.
 intros K9 J Cert Lim HK Pt.
 assert (K7:(7<=ka)%nat) by lia.
 assert (S2:(ka+7<=@lin3h16_e511_scale.spanT true 2)%nat) by (change (@lin3h16_e511_scale.spanT true 2) with 34%nat;lia).
 pose proof (two_wide ka j 17 17 0 K9 J Cert) as (HD & HR & H4 & Hl & HW & Hin0 & Htest0 & Hcert).
 pose proof lin3h36_four.lam3_sixteen as L4.
 assert (Min:forall u, (u<=U)%nat -> vL lam3 (kap3K ka) (am ka u)=lam3^Z.of_nat u*BL ka).
 { intros u Hu. exact (lin3h70_link.amount_price true ka u K7 S2 (Lim u Hu)). }
 pose proof (Min 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0.
 assert (Lo0:lin3e40_l3.lo3K ka<=am ka 0).
 { assert (M:massG (e2 ka) (W2 ka) (cfL (dlam (e2 ka)) 0 0) (am ka 0)).
   { unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,M0,lin3h87_two.unit_two. unfold cfL.
     change (Z.of_nat 0) with 0. change (Z.of_nat (0-0)) with 0. rewrite !Z.pow_0_r. ring. }
   destruct (Htest0 0%nat 0%nat _ (le_n _) ltac:(lia) ltac:(lia) M) as ((Lo & _) & _).
   rewrite lin3h87_two.e2_low in Lo. exact Lo. }
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 rewrite lin3h87_two.unit_two in HW.
 split.
 { intros u Hu. unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,(Min u Hu),lin3h87_two.unit_two. reflexivity. }
 split;[|exact Hcert].
 intros u k v Hk Hu Hkk M. unfold massG in M. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,lin3h87_two.unit_two in M.
 assert (Mc:vL lam3 (kap3K ka) v=factor (upperP ka) lam2*((cfL lam3 u k*(muL lam2*lam2^2))*seedL ka)).
 { rewrite M,lin3h87_two.base_form. apply alg_u. }
 apply (lin3h87_two.two_okP ka _ v K9 (Z.divide_mul_r _ _ _ (Z.divide_mul_r _ _ _ (Z.divide_refl _))) Mc). split.
 - apply (Z.le_trans _ _ _ Lo0).
   pose proof (cf_pos lam3 u k ltac:(lia)) as Cp.
   apply (lin3h87_two.mono_vl lam3 (kap3K ka) (BL ka) _ _ 1 (cfL lam3 u k) ltac:(lia) HW Cp);[rewrite M0;symmetry;apply Z.mul_1_l|exact M].
 - pose proof (cf_rect lam3 u k U K ltac:(lia) Hk Hu Hkk HK) as Ch.
   exact (lin3h75_stop.corner_top lam3 (kap3K ka) (threshold ka 1) 0 (BL ka) v _ _ U K (lin3e40_l3.M3K ka) ltac:(lia)
     (lin3h87_two.top_threshold ka) HW HK Ch eq_refl Pt M).
Qed.
Theorem three_clockP ka w U2 K2 (U3 K3:nat) :
 (9<=ka<=17)%nat ->
 lin3e272_lift.frozenLifts (lin3e272_lift.contactWidth ka) (ka+9) w (lin3e267_law.target ka 1) ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 -> (16+4*U3<=U2)%nat -> (6+2*U3<=K2)%nat -> (K3<=U3)%nat ->
 priceTest (lamT 2) (threshold ka 2) (lamT 2^Z.of_nat U3*TBL ka) K3 ->
 rowRect (e4 ka w) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (e2 ka) (am ka 0)) U3 K3.
Proof.
 intros K Lf R2 H2 HK2 HK Pt. assert (K3':(3<=ka)%nat) by lia.
 set (G:=Z.to_N (Z.max (4096*(p4 (upstairs ka)*p4 (upstairs ka))) (B0of (upstairs ka) (dM (e2 ka))))).
 pose proof (lin3h50_bridge.list_length (e2 ka) (fun u=>am ka u) 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3h50_bridge.ladder_list (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 R2 4) as L.
 set (rs:=rowList (e2 ka) (am ka 0) 5) in *.
 assert (Hn:(1<=length rs<=S 4)%nat) by (rewrite Len;lia).
 assert (Ri:rich (upstairs ka) G) by (unfold rich,G;lia).
 assert (G0:readyGap (e2 ka) (rs,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. change (dP (e2 ka)) with (upstairs ka). unfold G. lia. }
 assert (R3:rowRect (e4 ka w) (W4 ka (lin3h30_ladder.coefAt 4 (length rs-1))) (xinR (e2 ka) (fun u=>am ka u) 4 rs G) U3 K3).
 { apply (lin3h75_stop.three_rectP ka w _ _ U3 K3 K Lf (coef_pos _ _) (coef_div _ _) HK).
   - intros m Hm.
     pose proof (massQ (e2 ka) (W2 ka) _ U2 K2 R2 m 4 rs G L Hn ltac:(lia) ltac:(rewrite Len;lia) Ri G0) as M.
     unfold upMass in M. cbn [dlam dkap dP d3K] in M.
     rewrite (lin3e41_fin.kapT_S ka 1),(lin3e41_fin.lamT_S 1).
     rewrite M. rewrite <-lam3_T. change (PL ka 2) with (upstairs ka).
     rewrite (cf_coef 4 (length rs-1) ltac:(rewrite Len;lia)). unfold W2.
     generalize (lamNext lam3^Z.of_nat m),(factor (upstairs ka) lam3),(cfL lam3 4 (length rs-1)),(factor (upperP ka) lam2),(lin3h22_values.wt 0),(seedL ka).
     intros. ring.
   - apply (Z.le_trans _ _ _ (lo4_floor ka K3')).
     apply (born_floor (e2 ka) (W2 ka) _ U2 K2 4 rs G R2);[|cbn [dlo d3K];unfold lo3K,RloG;lia|exact L|exact Hn|lia|rewrite Len;lia|exact Ri|exact G0].
     cbn [dkap d3K]. exact (lin3e305_room.kap_all ka 1 K3').
   - assert (E:vL (lamT 2) (kapT ka 2) (xinR (e2 ka) (fun u=>am ka u) 4 rs G U3)=lamT 2^Z.of_nat U3*TBL ka).
     { pose proof (massQ (e2 ka) (W2 ka) _ U2 K2 R2 U3 4 rs G L Hn ltac:(lia) ltac:(rewrite Len;lia) Ri G0) as M.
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
 apply (rect_ext _ _ _ _ _ _ R3).
 intros n Hn'.
 exact (lin3h52_entry.xin_clock (e2 ka) (W2 ka) (fun u=>am ka u) U2 K2 R2 0%nat n G ltac:(lia) ltac:(lia)).
Qed.
Theorem next_priceX ka i cl h kc jc kk a b w W x U K U1 K1 B B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l 4 1*W) in
 (6<=ka)%nat -> (2<=i<=99)%nat -> rowRect e W x U K -> (K<=U)%nat ->
 B*(cfL l U K*W)<=2*l*4^Z.of_nat P ->
 1<=B1 -> (K1<=U1)%nat -> 2^40*B1*4^Z.of_nat K1<=B*l^Z.of_nat (U-(12+4*U1)) ->
 (mZ (span ka (S i)) | 15*W) -> (mZ (childH ka (S i)) | 15*W) ->
 (16<=U)%nat -> (12+4*U1<=U)%nat -> (6+2*U1<=K)%nat ->
 rowRect e1 W1 (childClock e (x 0%nat)) U1 K1 /\
 B1*(cfL (dlam e1) U1 K1*W1)<=2*dlam e1*4^Z.of_nat (dP e1).
Proof.
 intros e e1 P l W1 K6 I R HKU Cb HB1 HK1 Sl D1 D2 H16 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3h77_price.next_price0 ka i cl h kc jc kk a b w W x U K 4 (rowList e (x 0%nat) 5) G U1 K1 B B1) as T.
 cbv zeta in T. fold e e1 P l in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W1 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 replace (U-(4+4*U1+8))%nat with (U-(12+4*U1))%nat in T by lia.
 destruct (T K6 I R HKU Cb HB1 HK1 Sl D1 D2 (lin3h50_bridge.ladder_list e W x U K R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as (R1 & C1).
 split;[|exact C1].
 assert (Ch:lin3e41_tow.ChD e e1).
 { destruct (lin3h41_class.upper_widths ka (S i) K6 ltac:(lia)) as (Wa & _). unfold childH in Wa.
   exact (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w ltac:(lia) ltac:(lia)). }
 apply (rect_clock e e1 W1 _ (x 0%nat) U1 K1 Ch R1).
 exact (lin3h52_entry.xin_clock e W x U K R 0%nat 0%nat G ltac:(lia) ltac:(lia)).
Qed.
Theorem four_priceX ka w a b w' c0 x U3 K3 U5 K5 B B1 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) 4 1*W) in
 (9<=ka<=17)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lam2^2 | c0) ->
 B*(cfL (lamT 2) U3 K3*W)<=2*lamT 2*4^Z.of_nat P ->
 1<=B1 -> (K5<=U5)%nat -> 2^40*B1*4^Z.of_nat K5<=B*lamT 2^Z.of_nat (U3-(12+4*U5)) ->
 (16<=U3)%nat -> (12+4*U5<=U3)%nat -> (6+2*U5<=K3)%nat ->
 rowRect e5 W5 (childClock e (x 0%nat)) U5 K5 /\
 B1*(cfL (lamT 3) U5 K5*W5)<=2*lamT 3*4^Z.of_nat (dP e5).
Proof.
 intros e e5 P W W5 K R HKU C0 D0 Cb HB1 HK5 Sl H16 HU HK.
 set (G:=Z.to_N (Z.max (4096*(p4 P*p4 P)) (B0of P (dM e)))).
 pose proof (lin3h50_bridge.list_length e x 5) as Len. change (5/2)%nat with 2%nat in Len.
 pose proof (lin3h77_price.four_price ka w a b w' c0 x U3 K3 4 (rowList e (x 0%nat) 5) G U5 K5 B B1) as T.
 cbv zeta in T. fold e e5 P W in T. rewrite Len in T. change (2-1)%nat with 1%nat in T. fold W5 in T.
 assert (Ri:rich P G) by (unfold rich,G;lia).
 assert (G0:readyGap e (rowList e (x 0%nat) 5,G,None,None)).
 { unfold readyGap,lin3e34_tr.GI. fold P. unfold G. lia. }
 replace (U3-(4+4*U5+8))%nat with (U3-(12+4*U5))%nat in T by lia.
 destruct (T K R HKU C0 D0 Cb HB1 HK5 Sl (lin3h50_bridge.ladder_list e W x U3 K3 R 4) ltac:(lia) ltac:(lia) ltac:(lia) Ri G0)
   as (R1 & C1).
 split;[|exact C1].
 assert (Ch:lin3e41_tow.ChD e e5) by exact (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' ltac:(lia)).
 apply (rect_clock e e5 W5 _ (x 0%nat) U5 K5 Ch R1).
 exact (lin3h52_entry.xin_clock e W x U3 K3 R 0%nat 0%nat G ltac:(lia) ltac:(lia)).
Qed.
Section ChainP.
Variables (ka i0:nat) (cl:lin3e15_ucls.ucl) (h0 kc0 jc0 kk0:nat) (fa fb fw:nat->nat).
Variables (W0:Z) (x0:nat->Z) (Uf Kf:nat->nat) (Bf:nat->Z).
Local Notation rowX := (rowT ka i0 cl h0 kc0 jc0 kk0 fa fb fw).
Local Notation WX := (WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0).
Local Notation XX := (XT ka i0 cl h0 kc0 jc0 kk0 fa fb fw x0).
Definition priceInv (j:nat) : Prop :=
 rowRect (rowX j) (WX j) (XX j) (Uf j) (Kf j) /\
 Bf j*(cfL (dlam (rowX j)) (Uf j) (Kf j)*WX j)<=2*dlam (rowX j)*4^Z.of_nat (dP (rowX j)).
End ChainP.
Lemma unit_three ka : W4 ka (lin3h30_ladder.coefAt 4 1)=TBL ka.
Proof.
 unfold W4,lin3h70_third.thirdBaseL,lin3e566_weight.childWeight,lin3h68_price.basePriceL,lin3h68_root.startMassL,lin3h30_ladder.coefAt.
 change (4-1)%nat with 3%nat. rewrite (lin3h70_link.wt_power 3).
 change (Z.of_nat 1) with 1. change (Z.of_nat 3) with 3.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0%nat)) (factor (upstairs ka) lam3) (factor (upperP ka) lam2)
  (muL lam2) (muL lam3).
 generalize lam3 lam2. intros. ring.
Qed.
Lemma next_pow l p : 1<=p -> p<=l -> p^4<=lamNext l.
Proof.
 intros P L. unfold lamNext,muL.
 assert (A:p^2<=l*(4*l-3)) by nia.
 replace (p^4) with ((p^2)^2) by ring. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact A].
Qed.
Lemma lam_up i a : 0<=a -> 2^a<=lamT i -> 2^(4*a)<=lamT (S i).
Proof.
 intros A H. rewrite (lin3e41_fin.lamT_S i). replace (4*a) with (a*4) by ring. rewrite Z.pow_mul_r by lia.
 apply next_pow;[|exact H]. pose proof (Z.pow_pos_nonneg 2 a ltac:(lia) A). lia.
Qed.
