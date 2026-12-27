(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb d0_to_e12_ret d28_to_d44_partial d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel
 e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate e12_to_e17_bval e131_to_f44_vnil e16_to_e16_chk e17_to_e19_step
 e17_to_f74_low e184_to_e227_upper e197_to_e213_contact e19_to_e21_chk e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie e213_to_e220_choice
 e213_to_e221_partial e227_to_e335_child e22_aend_to_aend e232_to_e493_land e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall
 e308_factor_to_test e30_to_e40_chk e331_pack_to_pack e33_to_e115_p10 e35_to_e702_cancel e36_to_e78_old e38_to_e772_index e39_to_w08_pow
 e448_to_f23_slots e450_to_xi2_site e457_to_i08_pass e477_to_f03_head e499_to_e512_hit e51_to_e93_frz e56_to_e57_ev e650_to_xv4_visit e674_to_i47_put
 e678_to_e716_rear e687_to_x04_spent e708_to_x04_series e713_to_e722_cap e714_to_x04_gap e72_to_e76_stop e732_to_v12_mid e734_to_x03_tape
 e741_to_v11_wordall e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e758_to_i03_fold e774_to_e775_short e774_to_xf2_cut e774_to_xu8_good
 e775_to_w45_switch e775_to_xu2_fall e786_to_v10_fold e82_to_e456_cap e83_to_e89_tokj e84_to_e714_step e84_to_zq_form e89_to_e701_range
 e92_to_e509_factor ex4_to_xv5_root f11_to_f80_f12_child f14_to_v04_gain f14_to_v07_marg f14_to_v16_word f15_to_w59_price f17_to_h93_rows
 h92_to_x75_band h94_to_x28_fser i02_to_v14_face i05_to_w59_pinchs i47_to_v14_pinchs m1_to_m2_reent v04_band_to_bsite v14_to_v15_turn v16_to_xt6_lser
 v20_to_xm9_room v21_cthree_to_cthree w26_to_xt4_ohead xd0_to_zg_restnum xp0_to_xt6_three xv3_to_ya5_walk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3xd9_head.
(* the closing token that drops to the word q = P-1 in front of a whole train P, reaches the first marker (0 <= Y) and
   switches there (2Y < 4^P): it runs through the whole train.  x is the token at scale P, Y = 33*4^P - chargeAt P x. *)
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3e15_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e17_word
 lin3e17_abs lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend lin3e35_hcr lin3e35_kap lin3e35_wok lin3e28_merge lin3e774_residue lin3e774_clock
 lin3e774_switch lin3e774_land lin3e774_tail lin3e774_path lin3e772_res lin3e775_bill lin3e775_short lin3e775_end lin3e775_finish lin3e775_drop
 lin3e775_base lin3v04_land lin3v04_base lin3e108_end lin3e772_index lin3e767_cross lin3e40_w4.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma scaleP ka : (3<=ka)%nat -> exists q,PK ka=S q /\ (2<=hK ka<q)%nat /\ (3*hK ka+4<=PK ka)%nat /\ (100<=q)%nat.
Proof.
 intro K. pose proof (h_bd ka K) as Hh. pose proof (P_l ka K) as PL. unfold lK in PL.
 pose proof (LpN_lin (ka-1)) as Hl. exists (PK ka-1)%nat. lia.
Qed.
End lin3xd9_head.

Module lin3xd9_step.
(* A run of the machine through a token in front of a whole train. *)
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_place lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child
 lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e20_asc lin3e20_zone lin3e26_step lin3e26_chk lin3e24_end lin3e32_scal lin3e33_trunc.
Section Trunc.
Variables (P0 h : nat) (c c1 kp kc : Z).
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : (30 * cr = 22185 * (30 * FF P0 - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc (debc P0) 0)%Z.
Hypothesis Hres : ((cr + 255 * c) mod mZ h = 0)%Z.
Hypothesis HU0 : (0 <= U16 P0)%Z.
Hypothesis HP0 : 2 <= P0.
Hypothesis Hdeb : debB P0 = true.
Hypothesis Hcr0 : (0 <= cr)%Z.
Let HP : 1 <= P. Proof. unfold P. lia. Qed.
Let UK := (lin3d25_window.UoN P + lin3s6_kd.KdC P)%Z.
Notation InvT := (InvT P0 h c c1 kp kc cr).
Local Notation fB_big := (fB_big P0 h c HL cr Hres HP0).
Theorem e33_run k0 j Wa rhoa na Wb rhob nb lb xm x0 (rz : list Z) Gx R cf (m : nat) Bs2 a Rr Gx' R' :
  ResOK P0 c1 kp kc k0 j xm x0 [(Wa, rhoa, na, Wb, rhob, nb)] ->
  InvT xm x0 rz Gx R (resL (resL lb nb Wb) na Wa) cf ->
  1 <= m < length rz ->
  let rzp := firstn m rz in
  let rm := nth m rz 0%Z in
  (1021 * vv cr (last rzp 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let re := reOf cr (last rzp 0%Z) in
  let s1 := exS P (Z.to_N re) in
  let n1 := exN P (Z.to_N re) in
  let R1 := trailRuns (gapsOf P (skipn (S m) rz) ++ [Gx]) R in
  ge2 Bs2 -> (2 <= a)%N ->
  (forall l0 Bs, Arr l0 Bs P s1 n1 (Z.to_N (KR P - 3 * rm)) (den R1 0inf) -[tm]->+ Walk l0 (Bs2 ++ (6 + 3 * s1 + n1)%N :: Bs) a Rr) ->
  gapsR Bs2 ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) = [S0]^^(N.to_nat Gx') *> den R' 0inf ->
  exists cf', cf -[tm]->+ cf' /\ InvT x0 (Z.of_nat rhoa) (rzNext P0 cr rzp ++ [re]) Gx' R' lb cf' /\
    re = (256 * rm + cr)%Z /\ (Z.of_N (6 + 3 * s1 + n1) = KR P + 6 - 3 * re)%Z /\
    (Z.of_N (bOf (S P) s1) = KR P - 4 * re)%Z /\ (s1 <= 2 * LpN (S P))%N.
Proof.
  intros (Ca & Cb & Erb & Era & Ex0 & Hq0 & Hq5 & HWn & _) (X0 & HS & HX0 & Hne & HT & E30 & EL30) Hm rzp rm Hcap
    re s1 n1 R1 HBs2 Ha HRun EG'.
  pose proof (split_nth 0%Z rz m ltac:(lia)) as Erz. fold rzp rm in Erz.
  pose proof HT as (_ & Hrng & Hgeo & _).
  assert (Hrm : RangeZ P rm).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv Hr). }
  assert (Hsk : Forall (RangeZ P) (skipn (S m) rz)).
  { rewrite Erz in Hrng. apply Forall_app in Hrng as [_ Hr]. exact (Forall_inv_tail Hr). }
  destruct (fB_big rm Hrm) as [Hf1 Hf2]. fold P in Hf2.
  assert (Hge : ge2 (map (fB P0) (skipn (S m) rz))).
  { apply Forall_map. eapply Forall_impl; [|exact Hsk]. intros r Hr. cbv beta. destruct (fB_big r Hr). lia. }
  assert (Egs : map (fun Y => (Y - 2)%N) (map (fB P0) (skipn (S m) rz)) = gapsOf P (skipn (S m) rz)) by apply gaps_blk.
  assert (HSp : St26 P0 (resL (resL lb nb Wb) na Wa) X0 (map (fB P0) rzp) (fB P0 rm - 2) None None [] R1 cf).
  { unfold R1. rewrite <- Egs. apply StT_prefix; [lia|exact Hge|].
    rewrite Erz, map_app in HS. exact HS. }
  assert (Hnep : rzp <> []) by (apply firstn_ne; [(clear - Hm;lia)|exact Hne]).
  assert (HTp : TrG P h c cr rzp) by (apply TrG_firstn; exact HT).
  assert (E30p : (30 * hd 0%Z rzp = R30 P0 c1 kp kc (debc P0) xm)%Z) by (unfold rzp; rewrite hd_firstn by lia; exact E30).
  destruct (e26_front P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb Hcr0 k0 j Wa rhoa na Wb rhob nb lb rzp X0
              (map (fB P0) rzp) xm x0 (fB P0 rm - 2) None None [] R1 cf Ca Cb Erb Era Ex0 Hq0 Hq5 HWn HSp HX0
              (gaps_blk P rzp) Hnep HTp E30p EL30 ltac:(clear - HP0 Hf1 Hf2 Hres P rm;lia) Hcap)
    as (Ball & X0' & Run & HBall & ErevB & HX0' & EL30' & HT' & HTall & Hlen & E30' & Hs1 & HU & HbO & Hre0).
  fold P in Run, ErevB, HT', HTall, Hs1, HU, HbO. fold re in Run, HTall, Hs1, HU, HbO, Hre0. fold s1 n1 in Run, Hs1, HU, HbO.
  change (den (runsA P None (runsB P None (runsZ (Pnx P) [] R1))) 0inf) with (den R1 0inf) in Run.
  assert (EGm : (fB P0 rm - 2 - 4)%N = Z.to_N (KR P - 3 * rm)).
  { rewrite Hf2. pose proof (gap_big P rm HP HL Hrm). clear - H HP0 Hf1 Hres P rm;lia. }
  rewrite EGm in Run.
  pose proof (HRun lb Ball) as Run3.
  assert (EBall : Ball = rev (X0' :: map (fB P0) (rzNext P0 cr rzp)))
    by (apply (f_equal (@rev N)) in ErevB; rewrite rev_involutive in ErevB; exact ErevB).
  assert (Hne' : rzNext P0 cr rzp <> []).
  { intro E. rewrite E in Hlen. destruct rzp; [congruence|discriminate]. }
  exists (Walk lb (Bs2 ++ (6 + 3 * s1 + n1)%N :: Ball) a Rr).
  split; [eapply progress_trans; [exact Run|exact Run3]|].
  split; [|split; [exact (re_at cr rz m Hgeo Hm)|split; [exact HU|split; [exact HbO|exact Hs1]]]].
  exists X0'. split.
  { exists Bs2, a, Rr. split; [exact HBs2|]. split; [exact Ha|]. split.
    - f_equal. f_equal. rewrite map_app. cbn [map rev]. rewrite rev_app_distr. cbn [rev app]. rewrite EBall. cbn [rev].
      f_equal. unfold fB. fold P. rewrite <- HU, N2Z.id. reflexivity.
    - exact EG'. }
  split; [exact HX0'|]. split; [intro E; apply app_eq_nil in E as [_ E]; discriminate|].
  split; [exact HTall|]. split; [|exact EL30'].
  destruct (rzNext P0 cr rzp) as [|r0 t]; [congruence|exact E30'].
Qed.
End Trunc.
(* the window of x gives everything about the drop d = UKg P - x at scale q = P-1 *)
Import lin3e35_hcr lin3e36_res lin3e21_res lin3e36_deb lin3e36_resK lin3e83_law lin3e35_cst lin3e35_wok lin3e92_crossz lin3e30_gen lin3e35_size
 lin3e37_lean lin3e92_inv lin3e94_reg lin3e94_trunc lin3e108_end lin3e108_l1 lin3e108_l1s lin3e35_kap lin3e0_fastphi lin3e17_ret lin3m2_ahalf
 lin3d28_dd lin3e17_val lin3e774_residue lin3e772_index lin3v04_land lin3f01_enter lin3xd9_head.
Local Open Scope Z_scope.
Local Opaque KR.
End lin3xd9_step.

Module lin3xh4_ser.
(* the trail series behind a pile whose top token is hidden (one visible block fewer than usual) *)
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_full lin3e221_blocks lin3e308_gate lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e92_crossz lin3e705_price lin3f01_tight lin3f11_walk lin3f11_trail lin3h94_tail lin3h94_fold lin3h05_origin
 lin3e224_class lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3f01_enter.trailIndex lin3e699_pin.measured.
Theorem series_shortO2 o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let t:=S d in
 let a:=trailIndexO ka o h in let u:=turnsLeftO o m h in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*k+12<=cntA m o ->
 enables ka (j+2) t -> ~mergeOK ka (j+2) t -> (L6K ka<=g)%N ->
 (seriesW ka g t (tailSeedO o m+1) u (trlO ka i t g [] (finalPlanO o n h)) /\
  1<=u /\ 2*t+2*u<=cntA m o+2 /\ i=j+2) /\
 (4<=a /\ firstIndex o h=i0K ka+a /\ expOK i (2+t) /\ (2^pK ka<=160*Yq ka i (2+t))%Z) /\
 (valOKh ka (j+2) (2+t) /\ valOKh ka (j+2) (t+1) /\ (capK ka<=tokJ ka (j+2) (t+1))%Z).
Proof.
 intros ka m k j d h t a u i L Room2 En NoPay Pay.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 assert (Facts:4<=a /\ firstIndex o h=i0K ka+a /\ i=j+2 /\ 2*t<=firstIndex o h+2).
 { apply correct_dateO in L.
   unfold i,a,t,trailIndexO,pairBase,firstIndex,h,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. clear - A4 L Og a ka;lia. }
 pose proof (four_valid _ _ _ Lg) as V0.
 assert (V:valOKh ka (j+2) (2+t)) by (apply V0;unfold t;lia).
 unfold largeExp in Lg.
 assert (Ex:expOK i (2+t)) by (unfold expOK,t;lia).
 assert (P2:(2^pK ka<=160*Yq ka i (2+t))%Z).
 { rewrite Ei. pose proof (proj2 (merge_amount ka (j+2) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq ka (j+2) (2+t)) (2^pK ka)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (V1:valOKh ka (j+2) (t+1)) by (unfold valOKh in *;lia).
 pose proof (proj2 (enable_down ka (j+2) _ (t+1) K En ltac:(lia))) as C.
 split;[|split;[exact (conj A4 (conj X (conj Ex P2)))|exact (conj V (conj V1 C))]].
 assert (N:2*h+4<=cntA m o) by (unfold h;lia).
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m h N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 split;[|split;[exact U|split;[unfold firstIndex in *;lia|exact Ei]]].
 unfold finalPlanO. fold m ka u.
 destruct u as [|v] eqn:Eu;[lia|]. replace (S v-1) with v by (clear - A4 a;lia).
 assert (Tight:(2^pK ka<=1280*Yq ka i (2+t))%Z) by (clear - A4 P2 Pos a i ka t;lia).
 pose proof (count_tight ka i t _ _ v B D Ex H Tight) as Ct.
 assert (Sl:firstCount ka (tailOffsetO o m) (tailSeedO o m) v+2<=t).
 { unfold firstCount. exact (count_room ka i t _ _ v B D ltac:(unfold t;lia) Ex H P2). }
 assert (Ex1:expOK i (t+1)) by (unfold expOK in *;(clear - A4 Ei Lg M Sl a d i j ka m t;lia)).
 rewrite <-Ei in C.
 exact (plan_seriesW ka _ _ v i t g K B D Ct (or_introl Sl) H Ex1 Pay C).
Qed.
End lin3xh4_ser.

Module lin3xp0_room.
(* The room of the lean unit in CrossThree's own closing gap g = countM + 3 = gainM: at least 128*16^PK cells (gap_huge). The only premise on R is the
   stop itself (chooseStop = CrossThree, so R <= 5). No route, meter or trail enters, so the pinch, the fold and the child can all use it. *)
Import lin3e42_fast lin3e221_loop lin3e699_pin lin3e699_guard lin3e37_lean lin3e134_tok lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e224_class lin3e787_stop lin3f01_enter lin3e137_cnt lin3e700_space lin3e478_ratio lin3e478_gen
 lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site lin3e93_sweep lin3e220_choice lin3f27_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP lastTurn
 lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Section Room.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (6<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree.
Let g := N.of_nat (countM k (j+2) (S (2+d))+3).
Lemma gap_huge : 128*(p4 (PK k)*p4 (PK k))<=Z.of_N g.
Proof.
 destruct (lin3w26_lean.three_low n K7 Stop) as (Lo & Up). destruct (lin3w26_lean.three_prices n K7) as (_ & Y2 & _ & Ex & Vh & _). cbv zeta in Y2.
 fold k q j d in Lo,Up,Y2,Ex,Vh. assert (K:(3<=k)%nat) by lia. unfold g. change (S (2+d)) with (2+S d)%nat.
 assert (Cap:capK k<=tokJ k (j+2) (2+S d)).
 { apply (proj2 (lin3e134_tok.cross_Y k K (j+2) (2+S d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;unfold expOK in Ex;lia))). rewrite Y2.
   pose proof (lin3w02_s16gen.measured_pos k q). lia. }
 destruct (lin3v04_gain.gain_res k (j+2) (S d) K Vh Cap) as (_ & Eg & _). cbv zeta in Eg.
 destruct (lin3e92_inv.remT_range k K (j+2) (2+S d) ltac:(lia) Ex Cap) as (A1 & _).
 assert (RA:RegA (PK k)) by exact (lin3e42_fast.regA_PL k 0 K). pose proof (lin3e722_cap.og_full _ RA) as OG. cbv zeta in OG.
 rewrite Eg. unfold lin3e220_merge.gainM. rewrite !lin3e123_chk.p4_powz.
 replace (2^(2*Z.of_nat (PK k))) with (4^Z.of_nat (PK k)) by (change 4 with (2^2);rewrite <-Z.pow_mul_r by lia;reflexivity).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PK k)) ltac:(lia) ltac:(lia)) as Pp.
 set (A:=4^Z.of_nat (PK k)) in *. set (x:=remT k (j+2) (2+S d)) in *. clear - A1 OG Pp. nia.
Qed.
Theorem room_three : lin3v09_head.exactRoom k (j+2) (S d) g /\ p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (j+2) (S d) g).
Proof.
 destruct (lin3w26_lean.three_low n K7 Stop) as (Lo & Up). destruct (lin3w26_lean.three_prices n K7) as (_ & Y2 & _ & Ex & _ & _). cbv zeta in Y2.
 fold k q j d in Lo,Up,Y2,Ex. assert (K:(3<=k)%nat) by lia.
 pose proof (lin3x75_room.refused_token k (j+2) (S d) K ltac:(lia) Ex ltac:(rewrite Y2;lia)) as C.
 rewrite lin3x75_room.cap_small in C. pose proof gap_huge as G.
 unfold lin3v09_head.exactRoom,lin3v21_three.leanGap.
 pose proof (Z.mul_div_le (tokJ k (j+2+2) (S d+2)-14) 3 ltac:(lia)) as D.
 set (w:=(tokJ k (j+2+2) (S d+2)-14)/3) in *.
 pose proof (lin3e213_train.four_pos (PK k)) as F.
 pose proof (lin3e216_room.compare_p4 (P0K k) (PK k) ltac:(unfold PK;lia)) as U.
 assert (F4:4096<=p4 (PK k)).
 { pose proof (lin3e216_room.compare_p4 6 (PK k) ltac:(unfold PK;pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia)));lia)) as V. change (p4 6) with 4096 in V. exact V. }
 assert (Bg:11*p4 (PK k)+64+p4 (P0K k)<=Z.of_N g) by (clear - G F4 U;nia).
 pose proof (proj1 (proj2 (lin3e707_token.large_scale k K))) as F0. clear - C D Bg F4 U F0. split;[lia|]. rewrite Z2N.id by lia. lia.
Qed.
End Room.
End lin3xp0_room.

Module lin3xp0_threes.
(* The exit of the pinch's CrossThree with a lean head, from the site to the next level's shape (three_exit_strip). *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e137_cnt lin3e223_token lin3e368_origin lin3e36_res lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e20_zone lin3e223_place lin3e456_mar lin3e705_end lin3f01_site lin3e787_stop lin3e700_space lin3e712_rest lin3i05_law lin3i08_pass lin3i03_meter
 lin3e731_render lin3e136_foldv lin3f01_enter lin3f15_child lin3e220_choice lin3v04_pass lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation three_price := lin3v16_threes.three_price.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured previousGaps.
Theorem three_exit_strip n q rear src :
 let m:=S n in let k:=level n in let d:=3+2*(q+2) in
 let h:=18+4*q+2 in let u:=turnsLeft m h in
 k mod 4=2 -> 6<=k -> lastTurn k=q -> chooseStop k q=CrossThree ->
 lin3xp0_site.threeRoom n q -> lin3v21_three.leanHead n h (S d) ->
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false -> 4<=u ->
 tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (mergedR (p4 (upperP k)) false (lin3e456_mar.sweep_size m+3*PK k+9+u*(PK k+3)+S d) 3)
   (den (trailRuns (previousGaps k q) rear)) dst.
Proof.
 intros m k d h u K4 K7 Last Stop Guard Lh Lr Room Room2 U4 (h' & a & t & g & R & TD & Pay & At).
 set (p:=2*PK k+3).
 destruct (lin3i05_law.two_left n K4) as (Ev & Two). fold m in Ev,Two.
 destruct TD as (Ea & s & mm & CD & TDm). cbv zeta in TDm. fold k in Ea,TDm,CD.
 destruct TDm as (Hh & Ht & Hg & HR).
 destruct (three_price n q s mm K7 Last Stop CD) as (Rg & Cg & Bc & Cr & Res).
 cbv zeta in Rg,Cg,Bc,Cr,Res. fold k in Rg,Cg,Bc,Cr,Res. fold d in Rg,Cg,Bc,Cr,Res,HR,Hg,Ht.
 set (j:=firstIndex false (18+4*q)) in *.
 set (w:=lowerGap k j d (bigToken s mm)) in *.
 set (O:=trailRuns (previousGaps k q) rear) in *.
 replace (S (S (18+4*q))) with h in Hh by (unfold h;lia).
 subst h' t.
 unfold lin3xp0_site.threeRoom in Guard. cbv zeta in Guard. fold k d j in Guard.
 replace (S (S (18+4*q))) with h in Guard by (unfold h;lia).
 rewrite <-Hg in Lr,Guard.
 change (S (2+d)) with (2+S d) in Hg. rewrite <-Hg in Rg,Cg.
 assert (HI:den R 0inf=itemV (Bword (PK k) (N.of_nat (residueM k (j+2) (2+S d) w))) (den O 0inf)).
 { rewrite HR. exact (older_item k _ O). }
 rewrite Ea in At.
 pose proof (lin3xp0_three.three_pinch_strip n q (Fb1R m) g _ R O src Ev Two Room Room2 Stop Guard Lh U4 Pay Cg Rg Lr Bc Cr HI At) as T.
 cbv zeta in T. fold k m in T. fold p in Res. fold p in T. rewrite Res in T. exact T.
Qed.
End lin3xp0_threes.

Module lin3xp0_read.
(* The reading of the pinch's CrossThree with a lean head for the whole range 15/4 < R <= 5 (R = X/(256*1021 y), X = 2^pK, y = measured k q). leanBandX
   asks for the room in CrossThree's own closing gap (lin3xp0_site.threeRoom); lean_strip derives it from the stop and R > 15/4 alone. Front F1, size
   qeTL. *)
Import lin3e659_bound lin3e257_measured lin3e259_index lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e699_guard lin3e671_law lin3e220_choice
 lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e787_stop lin3f01_enter lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter
 lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL rootDate lin3e669_align.rootLen lin3e594_prefix.passGaps
 lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns
 olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Definition leanBandX n : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in let h:=18+4*q+2 in
 lin3xp0_site.threeRoom n q /\ lin3v21_three.leanHead n h (S d) /\
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z.
Theorem lean_strip n : let k:=level n in let q:=lastTurn k in
 6<=k -> lin3e787_stop.chooseStop k q=CrossThree -> (15*256*1021*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z -> leanBandX n.
Proof.
 intros k q K7 Stop Edge.
 destruct (lin3xp0_room.room_three n K7 Stop) as (Ex & Lg).
 pose proof (lin3w26_lean.lean_head n K7 Stop Edge) as Lh.
 destruct (lin3w26_lean.three_prices n K7) as (_ & _ & _ & _ & _ & Ix).
 fold k q in Ex,Lg,Lh,Ix.
 assert (Ei:i0K k+(trailIndex k (18+4*q+2)-2)=firstIndex false (18+4*q)+2) by (clear - Ix;lia).
 unfold leanBandX. fold k q. cbv zeta. rewrite Ei.
 split;[|split;[exact Lh|exact Lg]].
 unfold lin3xp0_site.threeRoom. cbv zeta. fold k. right.
 replace (S (S (18+4*q))) with (18+4*q+2) by (clear;lia). rewrite Ei. exact Ex.
Qed.
Local Transparent upperP.
Theorem three_reading_strip n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 6<=k -> lin3e787_stop.chooseStop k q=CrossThree -> leanBandX n ->
 4<=lin3v08_fold.uT n -> lin3v21_cthree.qeTL n+length gs+1<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (lin3v21_cthree.qeTL n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop (Gd & Lh & Lr) U4 Lim Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v21_cthree.qeTL,lin3v08_fold.uT in *. cbv zeta in *.
 destruct (lin3xp0_threes.three_exit_strip n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Gd Lh Lr
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 unfold lin3v04_pass.mergedR in At.
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) At) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
End lin3xp0_read.

Module lin3xu9_band.
(* The numbers of the cascade at a CrossTwo stop.  X = 4^PK, A = the merge's deficit two indices on, Y = its measured price.
   high_window: 2^pK <= 5 Y (the crossing does not fit: CrossTwo) and 19208 Y <= 4091 * 2^pK (R >= 4.69519) give 32 X + 64 PK + 1000 <= A, 2 A <= 69 X and a strip 1..3 of lin3xu2_core.onStrip.
   Nothing is left between this and MergeTwo (lin3xu9_site.cross_room): 2^pK <> 5 Y. *)
Import lin3e35_kap lin3e83_law lin3e92_inv lin3e134_tok lin3e772_index lin3e774_residue lin3xu2_seed lin3xu2_core.
Local Open Scope Z_scope.
Lemma pow_not_five p w : 0<=p -> 2^p<>5*w.
Proof.
 intro P. revert w. pattern p. apply natlike_ind;[intros w E;change (2^0) with 1 in E;lia| |exact P].
 intros y Hy IH w E. rewrite Z.pow_succ_r in E by exact Hy. apply (IH (3*w-2^y)). lia.
Qed.
Lemma high_alg a u z A P : 1024<=a -> 0<=u<=a -> 0<=z -> 0<=P -> 64*P+400<=a*a*a ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 19208*(5*z+2)<=4091*a -> a+1<=5*(5*z+2) ->
 960*A<=32728*(16*(a*a*a*a)) /\ 32*(16*(a*a*a*a))+64*P+1000<=A.
Proof.
 intros Ha Hu Hz HP0 HP HA Lo Hi. set (Y:=5*z+2) in *.
 assert (P2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P3:1024*(a*a)<=a*a*a) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 assert (H1:a*a*a*(19208*Y)<=a*a*a*(4091*a)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H2:a*a*(19208*Y)<=a*a*(4091*a)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H3:a*a*a*(a+1)<=a*a*a*(5*Y)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Hi]).
 assert (H4:1024*(a*Y)<=a*a*Y) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;[unfold Y;lia|exact P2]).
 assert (H5:0<=a*Y) by (apply Z.mul_nonneg_nonneg;unfold Y;lia).
 assert (H6:1024*(a*a*a)<=a*a*a*a) by (rewrite (Z.mul_comm (a*a*a) a);apply Z.mul_le_mono_nonneg_r;lia).
 replace (a*a*a*(19208*Y)) with (19208*(a*a*a*Y)) in H1 by ring. replace (a*a*a*(4091*a)) with (4091*(a*a*a*a)) in H1 by ring.
 replace (a*a*(19208*Y)) with (19208*(a*a*Y)) in H2 by ring. replace (a*a*(4091*a)) with (4091*(a*a*a)) in H2 by ring.
 replace (a*a*a*(a+1)) with (a*a*a*a+a*a*a) in H3 by ring. replace (a*a*a*(5*Y)) with (5*(a*a*a*Y)) in H3 by ring.
 assert (Zy:z<=Y /\ 1<=Y) by (unfold Y;lia).
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *. set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. set (d2:=a*a) in *. clearbody q3 q2 q1 d4 d3 d2 Y. split;lia.
Qed.
Theorem high_window k i j : let P:=PK k in let x:=remT k i j in (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 19208*Yq k i j<=4091*2^pK k -> 2^pK k<=5*Yq k i j ->
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x /\ 2*chargeAt P x<=69*scale P /\ exists i0,(i0<=2)%nat /\ onStrip P (S i0) x.
Proof.
 intros P x K J E Lo Hi.
 destruct (lin3v04_band.deficit_Y k i j K J E) as (z & U & Z0 & H3 & H4). rewrite U in Lo,Hi.
 pose proof (pow_not_five (pK k) (5*z+2) ltac:(unfold pK;(clear;lia))) as Ne.
 pose proof (proj1 (A_big k K)) as B.
 assert (Pb:64*Z.of_nat P+400<=2^pK k*2^pK k*2^pK k).
 { assert (Ep:Z.of_nat P=2*pK k+2) by (unfold P,PK,pK;lia).
   pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as G. rewrite Ep. set (a:=2^pK k) in *.
   assert (H1:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). assert (H2:1024*a*a<=a*a*a) by (apply Z.mul_le_mono_nonneg_r;(clear - B H1 Hi Ne a;lia)). lia. }
 pose proof (high_alg _ _ z _ (Z.of_nat P) B (u_le k K) Z0 (Nat2Z.is_nonneg _) Pb H3 Lo ltac:(lia)) as (Q1 & Q2).
 rewrite <-H4 in Q1,Q2. change (lin3e701_range.deficit k i j) with (chargeAt P x) in Q1,Q2. fold P in Q1,Q2. change (4^Z.of_nat P) with (scale P) in Q1,Q2.
 pose proof (scale_pos P) as Xp. split;[exact Q2|]. split;[lia|].
 assert (P3:(3<=P)%nat) by (pose proof (proj1 (lin3e38_sz.regP k K));fold P in H;lia).
 assert (S1:scale 1=4) by reflexivity. assert (S2:scale 2=16) by reflexivity. assert (S3:scale 3=64) by reflexivity.
 destruct (Z_le_gt_dec (60*chargeAt P x) (2008*scale P)) as [A1|A1];[exists 0%nat|destruct (Z_le_gt_dec (240*chargeAt P x) (8152*scale P)) as [A2|A2];[exists 1%nat|exists 2%nat]];(split;[(clear;lia)|]);
  apply strip_edges;try lia;rewrite ?S1,?S2,?S3;lia.
Qed.
End lin3xu9_band.

Module lin3xu9_route.
(* The reading behind a cascade stop, once over lin3xt6_route.Route.  Behind the last whole head v stand the dropped markers vs (any number, none allowed), a gap g and the frozen word WOv(p+1), p = 2PK+2-length vs.
   drops_route: any trail whose series is whole (lin3f11_walk.seriesW), any origin, any route, either parity of the last turn.  The exit `dropsP` (K1, head digit 1 - rt_x, residue 3, size dropsW) does not mention the number of markers.
   merge_drops: the instance MergeTwo. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque trailIndex measured previousGaps.
Definition dropsW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(2*PK (level n)+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1).
Definition dropsP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) K1 (1-rt_x RT) (dropsW RT u t) 3 e.
(* what stands behind the head *)
Notation dropsRear := lin3xv3_num.dropsRearR.
Theorem drops_route o n (RT:Route o n) Fb h a t v vs g p rest R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> dropsRear ka vs g p rest R Rr ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (dropsP RT u t) Rr.
Proof.
 intros ka u A4 Xa Hc Ser U4 T1 Bv (Pj & Pl & Bvs & Bg & Rg & HR & Wp).
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. intros d0 D0.
 destruct (lin3ya5_walk.drops_walkB (rt_r RT) ka (rt_x RT) (rt_f RT) (rt_w RT) _ u t v vs p _ g rest d0 Pj Pl X1 Xf R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bvs Bg Rg (lin3ya5_price.price_side ka _ p rest Wp) D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold dropsP,dropsW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+(2*PK ka+2)+3+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
Theorem merge_drops o n (RT:Route o n) Fb Q v vs g p rest R Rr :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let h:=S (S k) in let a:=lin3h94_tail.trailIndexO ka o h in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 lin3h05_origin.first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e787_stop.stopSpec ka j d lin3e787_stop.MergeTwo -> 4<=u ->
 (L6K ka<=v)%N -> lin3e707_token.broad ka v -> dropsRear ka vs g p rest R Rr ->
 rt_land RT Fb h a (S d) v (trailRuns (vs++[g]) R) (dropsP RT u (S d)) Rr.
Proof.
 intros ka k j d h a u L Room2 (_ & En & NoPay) U4 Pay Bv Rear.
 destruct (lin3xh4_ser.series_shortO2 o n Q v L Room2 En NoPay Pay) as ((Ser & _ & Sm & _) & (A4 & Xa & _ & _) & _).
 cbv zeta in Ser,Sm,A4,Xa. fold ka k j d in Ser,Sm,A4,Xa. fold h in Ser,Sm,A4,Xa. fold a u in Ser,Sm,A4,Xa.
 pose proof (count_smallO o n) as Cs. fold ka in Cs.
 exact (drops_route o n RT Fb h a (S d) v vs g p rest R Rr A4 Xa ltac:(unfold h;clear - Room2;lia) Ser ltac:(fold u;fold ka;clear - Sm Cs U4;lia) ltac:(fold ka;clear - Sm Cs U4;lia) Bv Rear).
Qed.
End lin3xu9_route.

Module lin3xv3_route.
(* The reading behind a CrossFour cascade, once over lin3xt6_route.Route, for every route with head digit 1 (pinch, fold, line).
   Behind the head v: dropped markers vs, a gap g, the shorter child's word, then the older word with a payable gap G0.  Exit olderP: KV, digit 1, residue 3, size olderW; the number of markers does not enter. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3d28_dd lin3e37_lean lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv
 lin3e83_law lin3e35_kap lin3e92_crossz lin3e96_ind lin3e224_class lin3f01_enter lin3e699_pin lin3e478_moves lin3e331_unit lin3f01_tight
 lin3e707_train lin3e213_train lin3e216_room lin3e93_sweep lin3f10_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone
 lin3h96_series lin3e196_train lin3e455_op lin3e456_mar lin3e457_read lin3e332_append lin3e705_end lin3f01_trail lin3f01_site lin3e700_space
 lin3f10_guard lin3i05_pinch lin3i05_unit lin3i05_res lin3e758_meter lin3i03_meter lin3e714_reserve lin3f14_child lin3e731_render lin3e136_foldv
 lin3e51_wakef lin3v21_tight lin3v21_walk lin3xt6_core lin3xt6_route lin3e220_choice lin3e223_token lin3e91_chain lin3e712_rest lin3e699_guard
 lin3e787_stop lin3xv3_num.
Local Open Scope nat_scope.
Local Opaque trailIndex measured previousGaps.
Definition olderW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+4*PK (level n)+11+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1).
Definition olderP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) KV 1 (olderW RT u t) 3 e.
Theorem older_route o n (RT:Route o n) Fb h a t v vs g p rest G0 R Rr :
 let ka:=level n in let u:=lin3h94_tail.turnsLeftO o (S n) h in
 rt_x RT=1 -> 4<=a -> firstIndex o h=i0K ka+a -> 2*h+4<=cntA (S n) o ->
 lin3f11_walk.seriesW ka v t (lin3h94_tail.tailSeedO o (S n)+1) u (trlO ka (i0K ka+(a-2)) t v [] (lin3h94_fold.finalPlanO o n h)) ->
 4<=u<=P0K ka -> 1<=t<=P0K ka -> lin3e707_token.broad ka v -> dropsRearR ka vs g p rest R (lin3f01_enter.olderRuns ka G0 Rr) ->
 lin3f15_child.rearPrice ka G0 -> lin3e105_skel.rN (N.of_nat G0-lin3e51_wakef.bneed (2*PK ka+3))=3 ->
 rt_land RT Fb h a t v (trailRuns (vs++[g]) R) (olderP RT u t) Rr.
Proof.
 intros ka u X1 A4 Xa Hc Ser U4 T1 Bv (Pj & Pl & Bvs & Bg & Rg & HR & Wp) RP RN.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold ka in Sz.
 apply (rt_open RT);[exact A4|exact Xa|exact Hc|]. fold ka. rewrite X1. intros d0 D0.
 destruct (lin3ya5_walk.older_walkB (rt_r RT) ka 1 (rt_f RT) (rt_w RT) _ u t v vs p _ g rest G0 d0 Pj Pl (le_n 1) ltac:(discriminate) R0 R1 K Ser U4 T1 ltac:(lia) Sz Bv Bvs Bg Rg (lin3ya5_price.price_side ka _ p rest Wp) RP RN D0)
   as (w & obj & len & e & Step & W & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold olderP,olderW. fold ka.
   replace (rt_w RT+u*(PK ka+3)+t+4*PK ka+11+(if lin3e709_walk.lastSide (rt_f RT) u then 0 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)) with w by lia. exact M.
 - exact (Eq R Rr HR).
Qed.
End lin3xv3_route.
